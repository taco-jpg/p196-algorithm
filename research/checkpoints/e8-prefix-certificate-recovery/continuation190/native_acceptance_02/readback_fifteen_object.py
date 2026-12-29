from pathlib import Path
import json,hashlib,os,subprocess,time
r=Path('/tmp/p196-root190-native'); repo=Path('/workspace/scratch/b18db2e8ff6b/repo'); dest=r/'binary-readback-objects';dest.mkdir(exist_ok=True)
objects=json.loads("[{\"relative\":\"objects/P196/NeutralNineCap/EightBulkTwelveCornerFifteenSixteenExclusion.olean\",\"git_blob\":\"86a033c5358997675a56e77fc2c3da589ccfe493\",\"bytes\":431368,\"sha256\":\"31bb67bd4b2a1bc291e245655b64f8b06f178907b146449b841e08c7ed098dbd\"}]")
env=os.environ.copy();env['GIT_OBJECT_DIRECTORY']=str(dest);env['GIT_ALTERNATE_OBJECT_DIRECTORIES']=str(repo/'.git/objects')
rows=[]
for o in objects:
 start=time.monotonic();p=subprocess.run(['git','-C',str(repo),'cat-file','blob',o['git_blob']],env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=180)
 if p.returncode:raise RuntimeError('Git binary readback failed for '+o['git_blob']+' exit '+str(p.returncode))
 b=p.stdout;assert b==(r/o['relative']).read_bytes();assert hashlib.sha256(b).hexdigest()==o['sha256'];assert len(b)==o['bytes'];rows.append({**o,'full_remote_bytes_equal_original':True,'seconds':time.monotonic()-start});print(json.dumps({'git_blob':o['git_blob'],'bytes_equal':True}),flush=True)
out={'schema':'p196.root190.original-object-remote-readback.v1','status':'PASS_FULL_BYTES_EQUAL_ORIGINAL','method':'git cat-file with separate fresh object directory and existing repo alternates','objects':rows,'new_compile':0,'new_replay':0,'original_artifact_requests':0}
(r/'ORIGINAL_OBJECT_FIFTEEN_READBACK.json').write_text(json.dumps(out,indent=2)+'\n')
