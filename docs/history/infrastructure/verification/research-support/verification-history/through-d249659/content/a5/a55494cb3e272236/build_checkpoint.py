"""Build exact Root106 entries only. No native, Git tree, commit or ref action."""
from pathlib import Path
import hashlib,json
L=Path('/workspace/library-files'); B=L/'p196-research-scratch-5c8c105226cc'; C=L/'p196-root95-coordination-5c8c105226cc'
P=Path(__file__).resolve().parent; I=P/'inputs'; I.mkdir(parents=True,exist_ok=True)
E={}; NEW={}; KNOWN=set(); PACKETS=[]
def dig(b): return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def pin(p): return dict(path=str(p),**dig(p.read_bytes()))
def gid(r): return r.get('physical_git_blob',r.get('git_blob',r.get('blob',r.get('sha'))))
def add(dest,r,physical=False):
 assert not dest.startswith('/') and '..' not in Path(dest).parts and not dest.endswith('.olean'),dest
 h=gid(r); assert isinstance(h,str) and len(h)==40
 e=dict(path=dest,mode='100644',type='blob',sha=h)
 if dest in E: assert E[dest]==e,('duplicate',dest)
 E[dest]=e
 if physical: KNOWN.add(h)
def file(dest,p,physical=False,new=False,expected=None):
 r=pin(p)
 if expected: assert r['git_blob']==expected,(p,r)
 add(dest,r,physical)
 if new and r['git_blob'] not in KNOWN: NEW[r['git_blob']]=r
 return r
def rows(d):
 if isinstance(d,list): return d
 for k in ['files','entries','payloads','bodies']:
  if isinstance(d.get(k),list): return d[k]
 raise ValueError('no payload list')
def packet(p,dest,expected):
 assert pin(p)['git_blob']==expected,(p,pin(p))
 rr=rows(json.loads(p.read_bytes()))
 for r in rr:
  rel=r.get('relative_path',r.get('path',r.get('name')))
  if Path(rel).is_absolute(): rel=Path(rel).name
  add(dest+'/'+rel,r,True)
 file(dest+'/publication_map.json',p,True)
 PACKETS.append(dict(map=pin(p),checkpoint_prefix=dest,payload_paths=len(rr)))
def dump(p,d): p.write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
def snap(p,name):
 q=I/name; q.parent.mkdir(parents=True,exist_ok=True); b=p.read_bytes()
 if q.exists(): assert q.read_bytes()==b,('changed snapshot',name)
 else: q.write_bytes(b)
 return q
KNOWN.update(r['sha'] for r in json.loads((C/'root105_checkpoint_entries.json').read_bytes()))
for rel,dest,h in [
 ('p196-root105-3779-retry-control-publication-5c8c105226cc/remote_capsule.json','accepted/3779/controls','cb0d8a3a03fe74da7d638ffc66bf371214c38aab'),
 ('p196-3779-accepted-evidence-5c8c105226cc/path_map.json','accepted/3779/actual','5bf015328a0b7d719b239befbc03c57c3c59bec7'),
 ('p196-root105-six-two-one-peer-repair-5c8c105226cc/remote_publication.json','pending/621/source','68a9751bb615a84b89093f29c5b66254f3f24e2f'),
 ('p196-root105-six-two-one-review-5c8c105226cc/path_map.json','pending/621/peer','96693022a141480f0c3f796cb0ec3381e37071a5'),
 ('p196-root105-621-control-publication-5c8c105226cc/remote_capsule.json','pending/621/controls','05605095a861592ddd786b361123249ef44b759d'),
 ('p196-root106-three-three-five-source-5c8c105226cc/remote_publication.json','pending/335/source','2f51c28e04183a9a6b99094ed6eb720390755aec'),
 ('p196-root106-three-three-five-review-5c8c105226cc/path_map.json','pending/335/peer','85db0dde1a8e3ccd97bfe250f97baccfdc66fc3b'),
 ('p196-root106-three-seven-seven-selected-source-5c8c105226cc/remote_publication.json','pending/377_selected/source','18daaf9fdcb0b526bd494ed9dbaa2f3356c5ab68'),
 ('p196-root106-six-two-six-three-source-5c8c105226cc/remote_publication.json','pending/6263/source','431f1e87ebd1eab71f435be6eb494cb96cdb3516'),
 ('p196-root106-fourth-selected-failed-evidence-5c8c105226cc/path_map.json','pending/d9/actual_failure','1372759f23f8298cb4e7e5c54efa82923f9755e7')
]: packet(L/rel,dest,h)
for rel,dest,h in [
 ('p196-root105-3779-retry-control-publication-5c8c105226cc/publication_receipt.json','accepted/3779/control_receipt.json','54e0b5dd14eecf0eca9989eb7921dd28213190ec'),
 ('p196-3779-accepted-evidence-5c8c105226cc/publication_receipt.json','accepted/3779/actual_receipt.json','2f466272c9c22fbe24e1d39cc321061cb8339ae3'),
 ('p196-root105-six-two-one-review-5c8c105226cc/publication_receipt.json','pending/621/peer/publication_receipt.json','637e2cc4a7e97b21757a2718d5b05649f6424164'),
 ('p196-root105-six-two-one-review-5c8c105226cc/qualification_clarification.json','pending/621/peer/qualification_clarification.json','9786f50386943dbc41010cf9ab5ca2d198f8edfc'),
 ('p196-root105-621-control-publication-5c8c105226cc/publication_receipt.json','pending/621/control_receipt.json','ffdc4bed799d9c359c38cdc935eb1ed88731d689'),
 ('p196-root106-three-three-five-review-5c8c105226cc/remote_publication_receipt.json','pending/335/peer/publication_receipt.json','aea9de918c5f1acd7989c60d67f1ffba5a700104'),
 ('p196-root106-fourth-selected-failed-evidence-5c8c105226cc/publication_receipt.json','pending/d9/actual_failure/publication_receipt.json','9036e3fe887e33a0e54eba6316b496a8a2a45a90')
]: file(dest,L/rel,True,expected=h)
for name,h in [('original_controls','e02a0cdbac680f52c45cd302d70a6824fc8e2bb1'),('original_failure','4a8ae80f0265c8246e1124bcae319223c1c7f375'),('repair_peer','2a30243ee4af437cf79a898de335e3e5bc3f32e5')]:
 add('accepted/3779/history/'+name+'.json',{'git_blob':h},True)
add('pending/621/original_source_map.json',{'git_blob':'3dd68bc63272bc335238df5789c37e0dd35cf752'},True)
file('pending/621/control_coordination.json',C/'621_control_publication.json',new=True)
thin=I/'thin_inventory.json';t=json.loads(thin.read_bytes())
for r in t['entries']: add(r['path'],r,True)
file('accepted/boundary_thin/merged_inventory.json',thin,new=True)
PACKETS.append(dict(kind='thin_complete_archives_and_actual',inventory=pin(thin)))
r=L/'p196-root105-fourth-selected-controls-export-5c8c105226cc';p=r/'publication_receipt.json';d=json.loads(p.read_bytes())
assert len(d['published'])==35 and d['archive']['carrier_count']==29
w=B/'root105-fourth-selected-native-v1'
for x in d['published']:
 assert x['whole_readback'] is True
 q=Path(x['path'])
 if q.is_relative_to(r): rel='archive/'+str(q.relative_to(r))
 elif q.is_relative_to(w): rel='context/'+str(q.relative_to(w))
 else: raise ValueError(str(q))
 add('pending/d9/controls/'+rel,x,True)
file('pending/d9/controls/publication_receipt.json',p,True,expected='b5485c10a84f76d683c1188633d8d35601cfe57c')
PACKETS.append(dict(kind='D9_complete35_body_controls',receipt=pin(p),archive_members=2258))
r=L/'p196-root106-seven-high-supplier-5c8c105226cc'
for name,h in [('native_gate.json','20743a7c581ebb4ff37df896774ab19773982e4d'),('strict_receipt.json','305baf076d9662409e329ce792d8fc988d7d3804')]:
 file('supplier_handoff/seven_high/'+name,r/name,True,expected=h)
for name in ['original_provider_record.json','accepted_private_theorem.txt']:
 file('supplier_handoff/seven_high/'+name,snap(r/name,'seven_high/'+name),new=True)
add('supplier_handoff/seven_high/Actual196TwoFourteenOuterBoundary.lean',{'git_blob':'de5b0621ffb4734ff45dbc6c8bba3d6a4d5744f0'},True)
file('coordination/root106_issue_snapshot.md',snap(C/'root106_current_issue.md','root106_issue_snapshot.md'),new=True)
status=dict(schema='p196.root106.fixed31-status.v1',p196_status='UNDECIDED',checkpoint_prefix='research/checkpoints/direct196-5c8c/root106',
 parent_commit='46639d4f8a6e09e690c16d6bfd50023bfac08e5a',parent_tree='d8acdc4286a8d99608207a111066dd212e725dd3',
 accepted_modules=31,full_theorem_assertions=73,predicate_bodies=39,required_successful_actions=124,inherited_root105_boundary=[29,69,37,116],
 new_accepted=[
 dict(module='P196.Direct196Overflow.BThreeSevenSevenNineReturn',full=2,predicates=1,required_successes=4,actual_map='5bf015328a0b7d719b239befbc03c57c3c59bec7',outcome='68dfb1e7288324dda108eb5d11404a6d40da6363',controls='cb0d8a3a03fe74da7d638ffc66bf371214c38aab'),
 dict(module='P196.Direct196Overflow.BThirteenNineElevenBoundary',full=2,predicates=1,required_successes=4,actual_map='5171b15cfaf99fa3b23445eed8c1870a2224009e',outcome='991697d182ef964c74b7e1f67b012979f6e6765c',control_archive='a571d99de5634f29b1b76a8defe8aee5a783231a')],
 d9=dict(status='FAILED_PRESERVED',strict='PASS',strict_seconds=212.63707857499685,replay='WALL_TIMEOUT',replay_seconds=1200.1557798680005,replay_exit=-9,replay_log='EMPTY',imported_audit='NOT_RUN',full_type_audit='NOT_RUN',thin='NOT_RUN',accepted_targets=0,cause='No mathematical diagnostic; no OOM or mathematical-cause inference.'),
 selected621=dict(status_at_control_export='PREPARED_NOT_RUN',checkpoint_acceptance='NOT_SELECTED',later_execution='Root announced first invocation after D9 collection; no621 native result is selected in this fixed checkpoint.',source='c3c669cf0e0784cdb4a8ef49f1d8a680bfd3658d',peer='96693022a141480f0c3f796cb0ec3381e37071a5',controls='05605095a861592ddd786b361123249ef44b759d'),
 source_only=[dict(scope='335',source='92d5a2360e4a6c0c98270ff6ddb201256ad236eb',peer='85db0dde1a8e3ccd97bfe250f97baccfdc66fc3b',pending=['621']),dict(scope='377_selected',source='326d4e3ca9a947af631aa7d6c6d0629c87a1442c',pending=['621','335']),dict(scope='6263',source='a361becbaab65affb9eac7b483f1287bb3507254',pending=['621'])],
 qualifications=['Historical provider gate counts/adoption status unchanged.','Earlier boundary core context remains partial; thin has a separate complete singleton outcome.','Original failed3779 context is preserved independently of its accepted retry.','No logical raw-object identity is represented as a physical Git leaf.','Later native outcomes remain outside this fixed acceptance boundary.'],
 native_actions_by_assembler=0,provider_builds=0,provider_replays=0,tree_creations=0,commit_creations=0,ref_mutations=0)
dump(P/'status.json',status);file('status.json',P/'status.json',new=True)
file('README.md',P/'README.md',new=True)
file('reproduction/build_checkpoint.py',Path(__file__).resolve(),new=True)
inventory=dict(schema='p196.root106.checkpoint-inventory.v1',checkpoint_prefix=status['checkpoint_prefix'],parent_commit=status['parent_commit'],parent_tree=status['parent_tree'],accepted_boundary=[31,73,39,124],packets=PACKETS,files=sorted(E.values(),key=lambda x:x['path']),existing_packet_bodies_reused_without_reupload=True,raw_object_leaves_are_physical_carriers_only=True,native_actions_by_assembler=0)
dump(P/'checkpoint_inventory.json',inventory);file('checkpoint_inventory.json',P/'checkpoint_inventory.json',new=True)
for h,r in NEW.items():assert pin(Path(r['path']))==r
new=[r for h,r in NEW.items() if h not in KNOWN]
dump(P/'checkpoint_entries.json',sorted(E.values(),key=lambda x:x['path']));dump(P/'new_blobs.json',new)
handoff=dict(schema='p196.root106.tree-handoff.v1',prefix=status['checkpoint_prefix'],parent_commit=status['parent_commit'],parent_tree=status['parent_tree'],entries=pin(P/'checkpoint_entries.json'),inventory=pin(P/'checkpoint_inventory.json'),status=pin(P/'status.json'),new_blob_list=pin(P/'new_blobs.json'),entry_count=len(E),unique_blob_count=len({r['sha'] for r in E.values()}),new_body_count=len(new),new_bytes=sum(r['bytes'] for r in new),accepted_boundary=[31,73,39,124],final_tree_and_commit_owner='/root',native_actions_by_assembler=0,ref_mutations=0)
dump(P/'handoff.json',handoff);print(json.dumps(handoff,indent=2))
