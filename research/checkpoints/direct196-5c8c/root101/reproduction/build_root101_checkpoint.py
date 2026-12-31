from pathlib import Path
import json,hashlib
C=Path(__file__).resolve().parent;L=Path('/workspace/library-files');E={};S={}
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
def capsule(p,dest):
 j=json.loads(p.read_bytes());w=Path(j['control_root'])
 for r in j['payloads']:add(dest+'/'+r['relative_path'],r,w/r['relative_path'])
 addfile(dest+'/publication_map.json',p)
def packet(p,dest,local=None):
 j=json.loads(p.read_bytes())
 for r in j.get('files',j.get('payloads',[])):
  rel=r.get('relative_path',r.get('path'));add(dest+'/'+rel,r,local/rel if local else None)
 addfile(dest+'/publication_map.json',p)
capsule(L/'p196-root100-thirteen-nine-eleven-control-publication-5c8c105226cc/remote_capsule.json','accepted/13911/controls')
w=L/'p196-13911-accepted-evidence-5c8c105226cc';packet(w/'remote_map.json','accepted/13911/actual_evidence',w)
addfile('accepted/13911/publication_receipt.json',w/'publication_receipt.json')
for folder,dest in [('p196-root98-six-fourteen-fifteen-boundary-source-5c8c105226cc','pending/boundary/source_packet'),('p196-root101-boundary-peer-5c8c105226cc','pending/boundary/independent_peer'),('p196-root101-three-five-two-bound-source-5c8c105226cc','pending/352bound/source_packet')]:
 w=L/folder;packet(w/'path_map.json',dest,w)
 if (w/'publication_receipt.json').exists():addfile(dest+'/publication_receipt.json',w/'publication_receipt.json')
for name in ['accepted22_current.md','root100_published.json','13911_acceptance_publication.json']:
 addfile('coordination/'+name,C/name)
report=dict(schema='p196.root101.actual-work-checkpoint.v1',parent_commit='975024b5e1af46fcca94aeb0b1cfc2ead2224399',parent_tree='b735d8c3db9473aa006668fa4421b7acb89916f9',accepted_modules_at_freeze=22,public_theorems_at_freeze=48,predicate_bodies_at_freeze=26,required_successful_actions_at_freeze=88,new_acceptances=['P196.Direct196Overflow.BThirteenNineElevenReturn'],pending={'boundary':'full7+3 predicates, whole peer640/0+18; native pending','352bound':'full1, author260/0, whole source packet remote; peer/native pending','8949':'397/0+28 source peer complete; additive2262 binding preparation active','61415':'412/0+16 source peer complete; native preparation queued','13011':'complete full2+2 source; independent peer active'},accepted_provider_recompilations=0,accepted_provider_replays=0,canonical_build_admission=False,branch_ref_mutations=0,p196_status='UNDECIDED',files=list(E.values()),local_source_pins=list(S.values()))
(C/'root101_checkpoint_inventory.json').write_text(json.dumps(report,indent=2)+'\n')
for name,dest in [('root101_README.md','README.md'),('build_root101_checkpoint.py','reproduction/build_root101_checkpoint.py'),('root101_checkpoint_inventory.json','checkpoint_inventory.json')]:addfile(dest,C/name)
(C/'root101_checkpoint_entries.json').write_text(json.dumps(list(E.values()),indent=2)+'\n')
(C/'root101_local_blobs.json').write_text(json.dumps(list(S.values()),indent=2)+'\n')
print(json.dumps(dict(entries=len(E),unique_local_blobs=len(S),bytes=sum(x['bytes'] for x in S.values())),indent=2))
