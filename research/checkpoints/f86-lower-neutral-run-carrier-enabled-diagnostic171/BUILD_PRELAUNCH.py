from pathlib import Path
import hashlib,json,shutil,time
R=Path(__file__).resolve().parent;P=R/'packet'
N=Path('/workspace/scratch/uniform-neutral-run-carrier-diagnostic-preparation170')
AUTH=Path('/workspace/scratch/root468-carrier-diagnostic-review171')
def pin(p):
 b=Path(p).read_bytes();return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
def copy(src,name):
 out=P/name;out.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(src,out);assert out.read_bytes()==Path(src).read_bytes()
assert not(N/'ACTIVATION_CONSUMED.json').exists() and not(N/'DIAGNOSTIC_RESULT.json').exists()
for name in ['ROOT_DIAGNOSTIC_AUTHORIZATION.json','CURRENT_CONTROL_REVIEW.json']:
 assert not(N/name).exists()
 shutil.copy2(AUTH/name,N/name);assert (N/name).read_bytes()==(AUTH/name).read_bytes()
a=json.loads((N/'ROOT_DIAGNOSTIC_AUTHORIZATION.json').read_text())
p=json.loads((N/'EXECUTION_PINSET.json').read_text())
assert a['native_enabled'] is True and a['new_processes_allowed']==1 and a['fence']==1
assert a['approved_preparation_commit']=='ad23b4baa4eaf3de6633a34805c611b8d9ae061d'
assert a['task']['expiresAt']-time.time_ns()//1000000>180000
assert a['execution_pinset']==pin(N/'EXECUTION_PINSET.json')
assert a['review']['binding']==pin(N/'CURRENT_CONTROL_REVIEW.json')
assert a['prior_full_history_lower_bound_seconds']=='447.78576110099588'
assert a['prior_comparable_native_seconds']=='295.73671175799588'
for name,binding in p['files'].items():
 assert pin(N/name)==binding;copy(N/name,name)
for name in ['EXECUTION_PINSET.json','ROOT_DIAGNOSTIC_AUTHORIZATION.json','CURRENT_CONTROL_REVIEW.json']:
 copy(N/name,name)
for name in ['DIAGNOSTIC_REVIEW.json','COMPLETE_BINDING.json']:
 copy(AUTH/name,'root_review/'+name)
copy(AUTH/'readback/SOURCE_READBACK.json','root_review/SOURCE_READBACK.json')
copy(N/'PUBLICATION_COMPLETE.json','reference/DISABLED_PUBLICATION_COMPLETE.json')
copy(N/'readback/SOURCE_READBACK.json','reference/DISABLED_SOURCE_READBACK.json')
scope={'schema':1,'status':'AUTHORIZED_SINGLE_CARRIER_DIAGNOSTIC_PENDING_COMPLETE_ENABLED_READBACK',
 'authority':pin(N/'ROOT_DIAGNOSTIC_AUTHORIZATION.json'),'review':a['review'],
 'review_readback':'a782262af368a2df09577bf4cda92583c38a6bff','task':a['task'],
 'approved_preparation_commit':a['approved_preparation_commit'],'source_commit':a['source_commit'],'source_root':a['source_root'],'source_readback':a['source_readback'],
 'scope':'One bounded marker-only carrier compile; no replay, literal audit, downstream stage or diagnostic-object admission.',
 'limits':a['limits'],'new_processes_allowed':1,'native_processes_started':0,
 'prior_full_history_lower_bound_seconds':a['prior_full_history_lower_bound_seconds'],
 'prior_comparable_native_seconds':a['prior_comparable_native_seconds'],
 'preparation_prose':'The pinned disabled preparation and historical issuance snapshot remain exact history; this separately reviewed grant controls the current one-process phase.',
 'acyclic_rule':'Authority names the already-existing disabled preparation. The external descriptor will name this later enabled commit after complete readback.',
 'original153_ledger_separate':True,'cost_reset':False,'P196':'UNDECIDED'}
(P/'ENABLED_PRELAUNCH_SCOPE.json').write_text(json.dumps(scope,indent=2)+'\n')
copy(R/'BUILD_PRELAUNCH.py','BUILD_PRELAUNCH.py')
files={str(x.relative_to(P)):x.read_text() for x in sorted(P.rglob('*')) if x.is_file()}
rows=[dict(path=name,**pin(P/name)) for name in files]
(R/'PUBLICATION_BUNDLE.json').write_text(json.dumps(dict(files=files,rows=rows),indent=2)+'\n')
print(json.dumps({'files':len(rows),'authority':scope['authority'],'pinset_files':len(p['files']),'native_calls':0,'seconds_to_expiry':(a['task']['expiresAt']-time.time_ns()//1000000)/1000}))
