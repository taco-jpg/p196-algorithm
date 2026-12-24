import hashlib,json,os,resource,subprocess,time,shutil
from pathlib import Path
root=Path('/workspace/scratch/41adaf5a294f/publication_common_repair/product_original_flags')
compiler='/workspace/scratch/41adaf5a294f/toolchains/lean-4.19.0-linux/bin/lean'
modules=['P196/Drafts/Agent1Agent104MonitorVerification/Agent107DFA','P196/FoldedDFAMonitor/NativeEncodingCompleteness/ProductWitness']
env=os.environ.copy();env['LEAN_PATH']='././.lake/build/lib/lean';env['LEAN_NUM_THREADS']='1'
def limits():resource.setrlimit(resource.RLIMIT_AS,(8589934592,8589934592))
out=root/'dfa_original_async';out.mkdir()
rows=[]
for mod in modules:
 stem=mod.split('/')[-1];obj=root/'lean/.lake/build/lib/lean'/(mod+'.olean')
 for ext in ['.olean','.ilean','.trace']:
  p=obj.with_suffix(ext)
  if p.exists():shutil.copyfile(p,out/(stem+'.before'+ext))
 cmd=[compiler,'-j1','././././'+mod+'.lean','-R','./././.','-o','././.lake/build/lib/lean/'+mod+'.olean','-i','././.lake/build/lib/lean/'+mod+'.ilean','-c','././.lake/build/ir/'+mod+'.c','--json']
 start=time.monotonic()
 with (out/(stem+'.log')).open('wb') as log:p=subprocess.run(cmd,cwd=root/'lean',env=env,stdout=log,stderr=subprocess.STDOUT,timeout=1200,preexec_fn=limits)
 digest=hashlib.file_digest(obj.open('rb'),'sha256').hexdigest() if obj.exists() else None
 if p.returncode==0:shutil.copyfile(obj,out/(stem+'.generated.olean'))
 row={'module':mod.replace('/','.'),'command':cmd,'exit':p.returncode,'seconds':time.monotonic()-start,'source_sha256':hashlib.sha256((root/'lean'/(mod+'.lean')).read_bytes()).hexdigest(),'olean_sha256':digest}
 rows.append(row)
 if p.returncode!=0:break
r={'status':'PASS_ORIGINAL_PRODUCT_OLEAN_REPRODUCED' if len(rows)==2 and rows[-1]['exit']==0 and rows[-1]['olean_sha256']=='635243f0d6e7b862ee4625d08fa4cb78200234558cf6aa3f57220382e3005693' else 'INCOMPLETE_OR_MISMATCH','rows':rows,'official_replay':False,'new_proof_acceptance':False,'limit_bytes':8589934592,'limit_seconds':1200}
(out/'receipt.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r))
