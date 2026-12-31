from pathlib import Path
import json,hashlib
C=Path(__file__).resolve().parent
L=Path('/workspace/library-files')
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
def capsule(p,dest):
 j=json.loads(p.read_bytes());w=Path(j['control_root'])
 for r in j['payloads']:add(dest+'/'+r['relative_path'],r,w/r['relative_path'])
 addfile(dest+'/publication_map.json',p)
def packet(p,dest,local=None):
 j=json.loads(p.read_bytes())
 for r in j['files']:
  rel=r.get('relative_path',r.get('path'));add(dest+'/'+rel,r,local/rel if local else None)
 addfile(dest+'/publication_map.json',p)
for key,folder,native in [('1302','p196-root97-thirteen-zero-two-control-publication-5c8c105226cc','root97-thirteen-zero-two-native-retry-v2'),('44selected','p196-root98-four-four-selected-control-publication-5c8c105226cc','root98-four-four-selected-native-v1')]:
 capsule(L/folder/'remote_capsule.json','accepted/'+key+'/controls')
 p=C/(key+'_acceptance_publication.json');j=json.loads(p.read_bytes())
 w=L/'p196-research-scratch-5c8c105226cc'/native
 for r in j['payloads']:
  f=Path(r['path']);assert f.is_relative_to(w)
  add('accepted/'+key+'/evidence/'+str(f.relative_to(w)),r,f)
 for r in j['metadata']:
  f=Path(r['path']);add('accepted/'+key+'/metadata/'+f.name,r,f)
 addfile('accepted/'+key+'/acceptance_publication.json',p)
w=L/'p196-root97-thirteen-nine-eleven-source-5c8c105226cc'
packet(w/'path_map.json','pending/13911',w)
addfile('pending/13911/publication_receipt.json',w/'publication_receipt.json')
packet(C/'checkpoint_peer_2262.json','pending/2262/independent_whole_peer')
w=L/'p196-root98-eight-nine-four-nine-source-5c8c105226cc'
packet(w/'path_map.json','pending/8949',w)
for name in ['accepted17_current.md','accepted1302_coordination.md','root8949_coordination.md','root98_published.json','root99_18710_collaboration.md']:
 addfile('coordination/'+name,C/name)
report=dict(schema='p196.root99.actual-work-checkpoint.v1',parent_commit='6be70c94f14bd495ed4905b03b73b491d0bfa540',parent_tree='7150ec46c670af0012e13d55afc82fbd32eabcb9',accepted_modules_at_freeze=18,public_theorems_at_freeze=42,predicate_bodies_at_freeze=21,required_successful_actions_at_freeze=72,new_acceptances=['P196.Direct196Overflow.BThirteenZeroTwoExclusion','P196.Direct196Overflow.BFourFourSelectedReturn'],pending={'89414':'two-target original native session35727 active; no paired acceptance counted at this freeze','2262_44124':'complete source and independent205/0+15 whole peer with all108 actual provider bodies/173 import edges; native preparation active','13911':'complete source/full1 expanded-predicate audit/exact124-provider plan; independent peer active','8949':'complete actual incoming source/full1 expanded predicate/exact131-provider graph;2262 native supplier explicitly pending; independent peer queued','61415':'Frontier continues new[15,8,16] incoming family and SAME377/7147 joins; old[15,8,15] entrance not substituted'},accepted_provider_recompilations=0,accepted_provider_replays=0,canonical_build_admission=False,branch_ref_mutations=0,p196_status='UNDECIDED',files=list(E.values()),local_source_pins=list(S.values()))
(C/'root99_checkpoint_inventory.json').write_text(json.dumps(report,indent=2)+'\n')
for name,dest in [('root99_README.md','README.md'),('build_root99_checkpoint.py','reproduction/build_root99_checkpoint.py'),('root99_checkpoint_inventory.json','checkpoint_inventory.json')]:addfile(dest,C/name)
(C/'root99_checkpoint_entries.json').write_text(json.dumps(list(E.values()),indent=2)+'\n')
(C/'root99_local_blobs.json').write_text(json.dumps(list(S.values()),indent=2)+'\n')
print(json.dumps(dict(entries=len(E),unique_local_blobs=len(S),bytes=sum(x['bytes'] for x in S.values())),indent=2))
