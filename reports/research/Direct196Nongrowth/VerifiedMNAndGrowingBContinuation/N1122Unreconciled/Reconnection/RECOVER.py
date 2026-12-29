from pathlib import Path
import hashlib, json
root=Path('/workspace/scratch/p196-388-N1122-high-native-v114')
out=root/'recovery-after-offline-1'
out.mkdir(exist_ok=True)
def pin_bytes(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(('blob '+str(len(b))+'\0').encode()+b).hexdigest()}
expected={'INPUT.json':'6dde35ac3c33c9a7dbcc5691520f386cecf02cd4','PLAN.json':'3ac7038340e2df82a8816b938ed5ba5de1d59ab4','RUN.py':'fb9393f2cdc16376e7f2277690b30833bed26661','audit/ImportedAudit.lean':'32b55f11be531660043f285fde9f2f8385cfced0','sources/P196/Direct196Nongrowth/NOneOneTwoTwoHighParents.lean':'a84482c676a766243dc33c533b774f435ab010f4'}
checks=[]
for rel,sha in expected.items():
 p=root/rel;b=p.read_bytes();v=pin_bytes(b)
 assert v['git_blob']==sha,(rel,v)
 checks.append({'path':str(p),**v,'exact_prepared_identity':True})
snapshots=[]
for rel,dest in [('RESULT.json','RESULT.running.snapshot.json'),('NATIVE_ATTEMPT_STARTED.json','NATIVE_ATTEMPT_STARTED.snapshot.json'),('logs/1-compile.stdout','1-compile.stdout.snapshot'),('logs/1-compile.stderr','1-compile.stderr.snapshot')]:
 b=(root/rel).read_bytes();p=out/dest
 if p.exists():assert p.read_bytes()==b,('existing_snapshot_changed',dest)
 else:p.write_bytes(b)
 snapshots.append({'original_path':str(root/rel),'snapshot_path':str(p),'name':dest,**pin_bytes(b),'body':b.decode('utf-8')})
result=json.loads((out/'RESULT.running.snapshot.json').read_text())
objects=[str(p) for p in (root/'objects').rglob('NOneOneTwoTwoHighParents.*') if p.is_file()]
assert result.get('status')=='RUNNING' and result.get('stages')==[] and objects==[], 'Recovered state changed; inspect exact new evidence before classification'
observed={'schema':'support388-N1122-recovered-nonterminal-evidence-v1','root':str(root),'output':str(out),'prepared_identity_checks':checks,'recovered_result':{'status':result.get('status'),'stages':result.get('stages'),'pin':pin_bytes((out/'RESULT.running.snapshot.json').read_bytes())},'target_object_paths':objects,'snapshot_files':[{k:v for k,v in row.items() if k!='body'} for row in snapshots],'terminal_result_observed':False,'accepted':False,'active_seconds':None,'cleanup_seconds':None,'remaining_seconds':None,'new_native_invocations':0,'restart':False,'process_liveness':'NOT_INFERRED_FROM_NONTERMINAL_FILE_OR_LOST_SESSION','qualification':'A stored RUNNING result and empty compile logs do not establish live execution, termination, timeout, declaration failure, acceptance, or final charge.'}
raw=json.dumps(observed,ensure_ascii=False,indent=2)+'\n';p=out/'RECOVERY_INSPECTION.json'
if p.exists():assert p.read_text()==raw
else:p.write_text(raw)
print(json.dumps({'inspection':observed,'inspection_pin':pin_bytes(raw.encode()),'inspection_raw':raw,'snapshots':snapshots},ensure_ascii=False))
