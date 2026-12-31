from pathlib import Path
import hashlib,json
C=Path(__file__).resolve().parent;L=Path('/workspace/library-files');B=L/'p196-research-scratch-5c8c105226cc';E={};NEW={}
def pin(p):
 b=p.read_bytes();return dict(path=str(p),bytes=len(b),characters=len(b.decode()),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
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
packet(L/'p196-352-accepted-evidence-5c8c105226cc/remote_map.json','accepted/352/actual_evidence')
packet(L/'p196-root101-13011-control-publication-5c8c105226cc/remote_capsule.json','accepted/13011/controls')
packet(L/'p196-13011-accepted-evidence-5c8c105226cc/path_map.json','accepted/13011/actual_evidence')
packet(L/'p196-root103-6105-control-publication-5c8c105226cc/remote_capsule.json','accepted/6105fourth/controls')
packet(L/'p196-6105fourth-accepted-evidence-5c8c105226cc/path_map.json','accepted/6105fourth/actual_evidence')
for tag in ['352','13011','6105fourth']:
 for suffix in ['acceptance_publication','control_publication']:
  p=C/(tag+'_'+suffix+'.json')
  if p.exists():addfile('accepted/'+tag+'/'+suffix+'.json',p,True)
packet(L/'p196-root103-fourth-selected-peer-5c8c105226cc/path_map.json','pending/fourth_selected/independent_peer')
for f in ['core.lean','core.audit.lean','thin.audit.lean','repair.json','report.json']:
 addfile('pending/boundary/name_repair_review/'+f,L/'p196-root104-boundary-name-repair-peer-5c8c105226cc'/f)
transport=L/'p196-root103-boundary-preparation-5c8c105226cc/failed_v1_root_transport.json'
for row in json.loads(transport.read_bytes()):add('pending/boundary/failed_v1/'+row['path'],row)
addfile('pending/boundary/failed_v1/transport_receipt.json',transport,True)
R=L/'p196-root103-61415-fourth-redundant-simp-v2-5c8c105226cc'
for name in ['BSixFourteenFifteenFourth.lean','BSixFourteenFifteenFourth.full6.audit.lean','repair.diff','repair.json','root_narrow_review.json']:
 addfile('pending/61415fourth/repair/'+name,R/name,True)
for name in ['outcome.json','strict-build.json','strict-build.log']:
 addfile('pending/61415fourth/failed_v1/'+name,R/'failed_v1'/name,True)
P=L/'p196-root104-three-seven-seven-nine-source-5c8c105226cc'
for name in ['build_source.py','BThreeSevenSevenNineReturn.lean','BThreeSevenSevenNineReturn.full2.audit.lean','public_types_and_inverse.json','dependency_plan.json']:
 addfile('pending/3779/source/'+name,P/name,True)
addfile('pending/3779/source/reference_parent.lean',P/'reference_parent.lean')
active=B/'root103-six-fourteen-fifteen-fourth-native-retry-v2/stage/attempts/BSixFourteenFifteenFourth/attempt01/outcome.json'
snapshot=C/'root104_fourth_retry_snapshot.json';snapshot.write_bytes(active.read_bytes());addfile('pending/61415fourth/retry_snapshot.json',snapshot,True)
for name in ['root103_published.json','root103_d9_3779_coordination.md']:
 addfile('coordination/'+name,C/name,True)
report=dict(schema='p196.root104.actual-work-checkpoint.v1',parent_commit='001c95b6c11e72fc39972b4df449af4d2a7651a4',parent_tree='a9c1f2f34c2660e433cf439a1a8802f62c7bc4d1',accepted_modules_through_6105fourth=27,public_theorems=58,predicate_bodies=33,required_successful_actions=108,actual_new_export_scopes=['352','13011','6105fourth'],pending_source_scopes=['61415fourth','boundary_pair','fourth_selected_pair','3779'],fourth_retry_snapshot=dict(session_id=1580,status=json.loads(snapshot.read_bytes())['status'],source_path=str(active),snapshot=pin(snapshot),qualification='This separately frozen observation is not added to the accepted count through6105fourth.'),provider_recompilations=0,provider_replays=0,p196_status='UNDECIDED',files=list(E.values()),raw_object_identifiers_are_logical=True,canonical_build_mutations=0,branch_ref_mutations=0)
(C/'root104_checkpoint_inventory.json').write_text(json.dumps(report,indent=2)+'\n')
for name,dest in [('root104_README.md','README.md'),('build_root104_checkpoint.py','reproduction/build_root104_checkpoint.py'),('root104_checkpoint_inventory.json','checkpoint_inventory.json')]:addfile(dest,C/name,True)
(C/'root104_checkpoint_entries.json').write_text(json.dumps(list(E.values()),indent=2)+'\n')
(C/'root104_new_blobs.json').write_text(json.dumps(list(NEW.values()),indent=2)+'\n')
print(json.dumps(dict(entries=len(E),new_blobs=len(NEW),new_bytes=sum(x['bytes'] for x in NEW.values())),indent=2))
