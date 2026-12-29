from pathlib import Path
import hashlib,json
C=Path(__file__).resolve().parent;L=Path('/workspace/library-files');E={};NEW={}
def pin(p):
 b=p.read_bytes();return dict(path=str(p),bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def add(dest,row):
 assert not dest.startswith('/') and '..' not in Path(dest).parts
 e=dict(path=dest,mode='100644',type='blob',sha=row.get('git_blob',row.get('blob')));assert e['sha']
 if dest in E:assert E[dest]==e
 E[dest]=e
def addfile(dest,p,new=False):
 q=pin(p);add(dest,q)
 if new:NEW[q['git_blob']]=q
def packet(p,dest):
 j=json.loads(p.read_bytes())
 for r in j['payloads'] if 'payloads' in j else j['files']:
  rel=r.get('relative_path',r.get('path',r.get('name')));add(dest+'/'+rel,r)
 addfile(dest+'/publication_map.json',p)
for scope in ['8949','61415']:
 packet(L/f'p196-root101-{scope}-control-publication-5c8c105226cc/remote_capsule.json','accepted/'+scope+'/controls')
 packet(C/f'checkpoint_{scope}_actualmap.json','accepted/'+scope+'/actual_evidence')
 for suffix in ['acceptance_publication','control_publication']:addfile('accepted/'+scope+'/'+suffix+'.json',C/f'{scope}_{suffix}.json',True)
packet(L/'p196-root102-352-controls-publication-5c8c105226cc/remote_capsule.json','pending/352/native_controls')
addfile('pending/352/control_publication.json',C/'352_control_publication.json',True)
addfile('pending/352/reproduction/build_capsule.py',L/'p196-root102-352-controls-publication-5c8c105226cc/build_capsule.py',True)
packet(L/'p196-SixTenFiveFourth-source-review-5c8c105226cc/path_map.json','pending/6105fourth/independent_peer')
packet(L/'p196-root102-six-fourteen-fifteen-nine-source-5c8c105226cc/path_map.json','pending/fourth_selected/source_packet')
addfile('pending/fourth_selected/publication_receipt.json',L/'p196-root102-six-fourteen-fifteen-nine-source-5c8c105226cc/publication_receipt.json')
W=L/'p196-research-scratch-5c8c105226cc/root102-three-five-two-bound-native-v1'
original=W/'stage/attempts/BThreeFiveTwoFourthBound/attempt01/outcome.json';x=json.loads(original.read_bytes())
assert x['status']=='RUNNING' and x['actions']==[],'native status changed; update factual checkpoint before freezing'
snapshot=C/'root103_352_running_snapshot.json';snapshot.write_bytes(original.read_bytes());addfile('pending/352/original_running_snapshot.json',snapshot,True)
for f in ['root102_published.json','root102_d9_coordination.md','accepted24_current.md']:addfile('coordination/'+f,C/f,True)
report=dict(schema='p196.root103.actual-work-checkpoint.v1',parent_commit='23b5faeccde8fb93290047d1436f023a32fc5c09',parent_tree='4539bf41c94178d18cd628a686e0ec76c9c89ec8',accepted_modules=24,public_theorems=51,predicate_bodies=29,required_successful_actions=96,actual_new_export_scopes=['8949','61415'],pending_source_scopes=['352','13011','6105fourth','61415fourth','boundary_pair','fourth_selected_pair'],native_snapshot=dict(session_id=41014,status=x['status'],original_path=str(original),snapshot=pin(snapshot)),provider_recompilations=0,provider_replays=0,p196_status='UNDECIDED',files=list(E.values()),raw_object_identifiers_are_logical=True,canonical_build_mutations=0,branch_ref_mutations=0)
(C/'root103_checkpoint_inventory.json').write_text(json.dumps(report,indent=2)+'\n')
for f,dest in [('root103_README.md','README.md'),('build_root103_checkpoint.py','reproduction/build_root103_checkpoint.py'),('root103_checkpoint_inventory.json','checkpoint_inventory.json')]:addfile(dest,C/f,True)
(C/'root103_checkpoint_entries.json').write_text(json.dumps(list(E.values()),indent=2)+'\n')
(C/'root103_new_blobs.json').write_text(json.dumps(list(NEW.values()),indent=2)+'\n')
print(json.dumps(dict(entries=len(E),new_blobs=len(NEW),new_bytes=sum(x['bytes'] for x in NEW.values())),indent=2))
