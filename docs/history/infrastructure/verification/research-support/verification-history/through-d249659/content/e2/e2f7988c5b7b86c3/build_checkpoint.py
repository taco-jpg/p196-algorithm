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
 for r in j.get('files',j.get('payloads',[])):
  rel=r.get('relative_path',r.get('path'));add(dest+'/'+rel,r,local/rel if local else None)
 addfile(dest+'/publication_map.json',p)
for key,folder,evidence in [
 ('89414_pair','p196-root98-eight-nine-four-fourteen-control-publication-5c8c105226cc','p196-89414-accepted-evidence-5c8c105226cc'),
 ('2262','p196-root100-two-two-six-two-control-publication-5c8c105226cc','p196-2262-accepted-evidence-5c8c105226cc')]:
 capsule(L/folder/'remote_capsule.json','accepted/'+key+'/controls')
 packet(L/evidence/'path_map.json','accepted/'+key+'/actual_evidence',L/evidence)
 meta='89414' if key=='89414_pair' else key
 for suffix in ['acceptance_publication.json','acceptance_rows.json']:
  addfile('accepted/'+key+'/'+suffix,C/(meta+'_'+suffix))
packet(C/'checkpoint_peer_13911.json','pending/13911/independent_whole_peer')
packet(C/'checkpoint_peer_8949.json','pending/8949/independent_whole_peer')
w=L/'p196-root98-six-fourteen-fifteen-source-5c8c105226cc'
packet(w/'path_map.json','pending/61415/source_packet',w)
addfile('pending/61415/source_packet/publication_receipt.json',w/'publication_receipt.json')
w=L/'p196-root100-six-fourteen-fifteen-peer-5c8c105226cc'
packet(w/'path_map.json','pending/61415/root_independent_peer',w)
w=L/'p196-root100-thirteen-zero-eleven-source-5c8c105226cc'
packet(w/'path_map.json','pending/13011/source_packet',w)
for name in ['accepted21_current.md','root100_13011_coordination.md','root100_8949_coordination.md','root99_published.json']:
 addfile('coordination/'+name,C/name)
report=dict(schema='p196.root100.actual-work-checkpoint.v1',parent_commit='82d08884c9c4558c71ebd2b48b2931431d3c494c',parent_tree='b8d1494df6472d503099762a59138e5896c68354',accepted_modules_at_freeze=21,public_theorems_at_freeze=47,predicate_bodies_at_freeze=25,required_successful_actions_at_freeze=84,new_acceptances=['P196.Direct196Overflow.BEightNineFourFourteenImpossible','P196.Direct196Overflow.BSixNineEdgeFourthReturn','P196.Direct196Overflow.BTwoTwoSixTwoObstruction'],pending={'13911':'independent380/0+24 source peer complete; native preparation active','8949':'independent397/0+28 source peer complete; actual2262 acceptance requires additive binding to frozen pending plan','61415':'independent412/0+16 source peer complete; stronger boundary is separate Frontier work','13011':'complete new full2/two-predicate source and exact130-provider plan; author268/0, independent peer queued'},accepted_provider_recompilations=0,accepted_provider_replays=0,canonical_build_admission=False,branch_ref_mutations=0,p196_status='UNDECIDED',files=list(E.values()),local_source_pins=list(S.values()))
(C/'root100_checkpoint_inventory.json').write_text(json.dumps(report,indent=2)+'\n')
for name,dest in [('root100_README.md','README.md'),('build_root100_checkpoint.py','reproduction/build_root100_checkpoint.py'),('root100_checkpoint_inventory.json','checkpoint_inventory.json')]:addfile(dest,C/name)
(C/'root100_checkpoint_entries.json').write_text(json.dumps(list(E.values()),indent=2)+'\n')
(C/'root100_local_blobs.json').write_text(json.dumps(list(S.values()),indent=2)+'\n')
print(json.dumps(dict(entries=len(E),unique_local_blobs=len(S),bytes=sum(x['bytes'] for x in S.values())),indent=2))
