from pathlib import Path
import json,hashlib
C=Path(__file__).resolve().parent
L=Path('/workspace/library-files')
B=L/'p196-research-scratch-5c8c105226cc'
E={};S={}
def pin(p):
 b=p.read_bytes();return dict(path=str(p),bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def add(dest,row,local=None):
 assert not dest.startswith('/') and '..' not in Path(dest).parts
 e=dict(path=dest,mode='100644',type='blob',sha=row['git_blob'])
 if dest in E:assert E[dest]==e
 E[dest]=e
 if local and Path(local).is_file():
  q=pin(Path(local));assert all(q[k]==row[k] for k in ['bytes','sha256','git_blob']),(dest,q,row)
  S.setdefault(q['git_blob'],q)
def addfile(dest,p):add(dest,pin(p),p)
def packet(name,dest,capsule=False):
 p=C/name;j=json.loads(p.read_bytes());w=Path(j['control_root']) if capsule else None
 for r in j.get('payloads',j.get('files',[])):
  rel=r.get('relative_path',r.get('path'));assert rel and not rel.startswith('/')
  add(dest+'/'+rel,r,w/rel if w else None)
 addfile(dest+'/publication_map.json',p)
packet('checkpoint_capsule_1302_failed.json','pending/1302/original_failed_native',True)
packet('checkpoint_peer_1302_whole.json','pending/1302/original_whole_peer')
packet('checkpoint_peer_1302_delta.json','pending/1302/rfl_delta_peer')
packet('checkpoint_peer_44_selected.json','pending/44_selected/whole_and_delta_peer')
packet('checkpoint_peer_89414.json','pending/89414/independent_whole_peer')
w=L/'p196-root96-thirteen-zero-two-source-5c8c105226cc'
for name in ['BThirteenZeroTwoExclusion.lean','BThirteenZeroTwoExclusion.full3.audit.lean','dependency_plan.json','author_checks.json','publication_receipt.json','list_take_repair.json','list_take_repair.patch','repair_publication.json']:
 addfile('pending/1302/selected/'+name,w/name)
for p in sorted((w/'original_01').iterdir()):
 if p.is_file():addfile('pending/1302/original_source/'+p.name,p)
w=L/'p196-root97-four-four-selected-source-5c8c105226cc'
for name in ['BFourFourSelectedReturn.lean','BFourFourSelectedReturn.full2.audit.lean','build_source.py','definition_inverse.json','publication_receipt.json','proof_only_repair.json','proof_only_repair.patch']:
 addfile('pending/44_selected/selected/'+name,w/name)
for p in sorted((w/'original_01').iterdir()):
 if p.is_file():addfile('pending/44_selected/original_source/'+p.name,p)
w=L/'p196-root97-two-two-six-two-source-5c8c105226cc'
for name in ['BTwoTwoSixTwoObstruction.lean','BTwoTwoSixTwoObstruction.full2.audit.lean','dependency_plan.json','author_checks.json','publication_receipt.json']:
 addfile('pending/2262_44124/'+name,w/name)
w=L/'p196-root96-cp162-provider-recovery-5c8c105226cc'
for name in ['index.json','restore_exact.py','restoration_report.json','publication_receipt.json']:
 addfile('recovery/cp162/'+name,w/name)
for name in ['accepted16_published.md','1302_13911_research_coordination.md','89414_2262_research_coordination.md','root97_published.json']:
 p=C/name
 if p.is_file():addfile('coordination/'+name,p)
retry=C/'checkpoint_capsule_1302_retry.json'
if retry.is_file():packet(retry.name,'pending/1302/retry_controls',True)
report=dict(schema='p196.root98.actual-work-checkpoint.v1',parent_commit='bf9b23a78a0bb8f50105e38cce59cdd4201bffaa',parent_tree='3bbd3dd9666543950f59f6d4504a4a8b1f8b72b5',accepted_modules_at_freeze=16,public_theorems_at_freeze=37,predicate_bodies_at_freeze=20,required_successful_actions_at_freeze=64,
 pending={'1302':'original strict failed at one remaining list-take goal; exact +6-byte rfl repair, whole89/16 plus delta55/7; fresh four-gate run active, no retry acceptance at checkpoint freeze','44_selected':'complete same-row consumer; original by_contra incompatibility replaced by exact +57-byte by_cases repair; whole/delta peer complete;1302 dependency still pending','89414':'complete exclusion and SAME6911/12 attachment; whole343/0+30 peer; CP162 original source/object pairs exactly recovered; native preparation active','2262_44124':'complete new two-exclusion source/full2 audit/exact108-provider plan; independent whole peer active','13911':'Frontier owns full SAME61415 return; preliminary argument recorded in coordination, no completed source claimed here'},
 original_1302_failed_actions=1,original_1302_successful_actions=0,accepted_provider_recompilations=0,accepted_provider_replays=0,canonical_build_admission=False,branch_ref_mutations=0,p196_status='UNDECIDED',files=list(E.values()),local_source_pins=list(S.values()))
(C/'root98_checkpoint_inventory.json').write_text(json.dumps(report,indent=2)+'\n')
for name,dest in [('root98_README.md','README.md'),('build_root98_checkpoint.py','reproduction/build_root98_checkpoint.py'),('root98_checkpoint_inventory.json','checkpoint_inventory.json')]:addfile(dest,C/name)
(C/'root98_checkpoint_entries.json').write_text(json.dumps(list(E.values()),indent=2)+'\n')
(C/'root98_local_blobs.json').write_text(json.dumps(list(S.values()),indent=2)+'\n')
print(json.dumps(dict(entries=len(E),unique_local_blobs=len(S),bytes=sum(x['bytes'] for x in S.values())),indent=2))
