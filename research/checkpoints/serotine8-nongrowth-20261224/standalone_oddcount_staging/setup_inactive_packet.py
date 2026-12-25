from pathlib import Path
import ast,hashlib,json,shutil,difflib
root=Path('/workspace/scratch/30fd3ccf47f1/p196-research8')
cp=root/'research/checkpoints/serotine8-nongrowth-20261224'
base=cp/'standalone_oddblock_staging'
stage=cp/'standalone_oddcount_staging';packet=stage/'packet'
def ident(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def put(p,b):
 assert not p.exists(),str(p)
 p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
c=json.loads((base/'packet/control.json').read_bytes())
assert c['original_module_count']==86 and c['new_module_count']==3 and c['new_endpoint_count']==4
assert ident((base/'packet/dependency_manifest.json').read_bytes())['sha256']=='7ec48dcbd213170aaec3ab51a45b753d6109c02b07065911e10929a739e1204d'
assert ident((base/'original_archives.json').read_bytes())['sha256']=='d0ee59784a5a99bca4d32c6ad48cd8a8a77f98edf35285df08240dcbdade3e66'
paths=[p for p in c['packet_files'] if p.startswith(('bundles/','helpers/','manifests/')) or p=='dependency_manifest.json']
assert len(paths)==17
rows=[]
for p in paths:
 raw=(base/'packet'/p).read_bytes();assert ident(raw)==c['packet_files'][p]
 put(packet/p,raw);rows.append({'path':p,**ident(raw)})
put(stage/'original_archives.json',(base/'original_archives.json').read_bytes())
diff=''
for name in ['gate.py','publish_receipt.py']:
 raw=(base/'packet'/name).read_text()
 new=raw.replace('oddblock','oddcount')
 if name=='publish_receipt.py':new=new.replace('Direct196OddBlock','Direct196OddCount')
 ast.parse(new);put(packet/name,new.encode())
 diff+=''.join(difflib.unified_diff(raw.splitlines(True),new.splitlines(True),fromfile='frozen_oddblock/packet/'+name,tofile='inactive_oddcount/packet/'+name))
put(stage/'controller_scope_diff.patch',diff.encode())
r={'schema':'p196-inactive-oddcount-dependency-clone-v1','status':'INACTIVE_SOURCE_HASHES_PENDING_NO_PREPARATION','source_pool':'standalone_oddblock_staging/packet','original_modules':86,'original_source_object_entries':172,'real_traces':75,'absent_traces':11,'expected_preparation_snapshots':827,'expected_snapshots_are_not_a_preparation_receipt':True,'planned_modules':3,'planned_endpoints':4,'planned_native_processes':7,'cloned_dependency_files':rows,'root_release_approved':False,'native_processes':0,'preparation_invocations':0,'remote_mutations':0,'active_prior_files_changed':False,'new_sources_frozen':False,'new_source_checkpoint':'PENDING_ROOT_SOURCE_CHECKPOINT'}
put(stage/'dependency_clone.json',(json.dumps(r,sort_keys=True,indent=2)+'\n').encode())
print(json.dumps({'stage':str(stage),'dependency_files':len(rows),'gate':ident((packet/'gate.py').read_bytes()),'publisher':ident((packet/'publish_receipt.py').read_bytes()),'native_processes':0,'preparation_invocations':0}))

