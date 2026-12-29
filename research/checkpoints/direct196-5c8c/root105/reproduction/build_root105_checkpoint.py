"""Assemble immutable Root105 entries/new-body list only; no commit or ref mutation."""
from pathlib import Path
import hashlib,json
C=Path(__file__).resolve().parent;L=Path('/workspace/library-files');B=L/'p196-research-scratch-5c8c105226cc'
E={};NEW={};KNOWN=set();SOURCES=[]
def dig(b):return dict(bytes=len(b),characters=len(b.decode()),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def pin(p):return dict(path=str(p),**dig(p.read_bytes()))
def gid(r):return r.get('git_blob',r.get('blob',r.get('sha')))
def add(dest,row):
 assert not dest.startswith('/') and '..' not in Path(dest).parts and not dest.endswith('.olean'),dest
 e=dict(path=dest,mode='100644',type='blob',sha=gid(row));assert e['sha'] and len(e['sha'])==40
 if dest in E:assert E[dest]==e,('conflicting duplicate path',dest)
 E[dest]=e
def addfile(dest,p,new=False):
 q=pin(p);add(dest,q)
 if new and q['git_blob'] not in KNOWN:NEW[q['git_blob']]=q
def rows(p):
 j=json.loads(p.read_bytes())
 return j if isinstance(j,list) else j.get('payloads',j.get('files',j.get('bodies')))
def packet(p,dest,physical=True):
 for r in rows(p):
  rel=r.get('relative_path',r.get('path',r.get('name')))
  if Path(rel).is_absolute():rel=Path(rel).name
  add(dest+'/'+rel,r)
  if physical:KNOWN.add(gid(r))
 addfile(dest+'/publication_map.json',p,new=not physical)
 if physical:KNOWN.add(pin(p)['git_blob'])
 SOURCES.append(dict(kind='complete_published_packet',map=pin(p),checkpoint_prefix=dest))
old_entries=json.loads((C/'root104_checkpoint_entries.json').read_bytes());KNOWN.update(e['sha'] for e in old_entries)

# Physical Fourth exports. Never add the logical raw-object Git as a text blob.
for tag,label in [('failed-v1','failed_v1_export'),('retry-controls','frozen_retry_controls'),('retry-acceptance','actual_retry')]:
 root=L/('p196-root103-61415-fourth-'+tag+'-export-5c8c105226cc');p=root/'publication_receipt.json';j=json.loads(p.read_bytes())
 for r in j['bodies']:
  assert r.get('physically_created') is True and r.get('whole_readback_exact') is True
  q=Path(r['path']);assert dig(q.read_bytes())['git_blob']==gid(r)
  if q.is_relative_to(root):rel='archive/'+str(q.relative_to(root))
  elif q.is_relative_to(B/'root103-six-fourteen-fifteen-fourth-native-retry-v2'):rel='context/'+str(q.relative_to(B/'root103-six-fourteen-fifteen-fourth-native-retry-v2'))
  elif q.is_relative_to(L/'p196-root103-61415-fourth-redundant-simp-v2-5c8c105226cc'):rel='repair/'+str(q.relative_to(L/'p196-root103-61415-fourth-redundant-simp-v2-5c8c105226cc'))
  else:rel='reproduction/'+q.name
  add('accepted/61415fourth/'+label+'/'+rel,r);KNOWN.add(gid(r))
 addfile('accepted/61415fourth/'+label+'/publication_receipt.json',p);KNOWN.add(pin(p)['git_blob'])
 SOURCES.append(dict(kind='complete_physical_fourth_export',tag=tag,receipt=pin(p)))

# The partial Boundary batch has exactly one accepted target and no completion.
partial=C/'root105_boundary_partial_remote_map.json'
assert pin(partial)['git_blob']=='2c91a9f7f8acacbebf5a209203eff647b85e472d'
packet(partial,'accepted/boundary_core/partial_v2_evidence')
transport=C/'root105_boundary_archive_publication.json';t=json.loads(transport.read_bytes())
assert pin(transport)['git_blob']=='8aa66a29818daf82a1558f8b5e29fc3ac7a22875' and t['physical_text_bodies']==62
for group in t['groups']:
 dest='history/boundary/control_archives/'+group['tag']
 for r in group['metadata']:add(dest+'/'+r['name']+'.json',r['pin']);KNOWN.add(gid(r['pin']))
 for r in group['parts']:add(dest+'/'+r['relative_path'],r);KNOWN.add(gid(r))
 add(dest+'/independent_transport_checks.json',group['independent_checks']['report']);KNOWN.add(gid(group['independent_checks']['report']))
add('history/boundary/control_archives/export_controller.py',t['source_export_controller']);KNOWN.add(gid(t['source_export_controller']))
add('history/boundary/control_archives/independent_verifier.py',t['verifier']);KNOWN.add(gid(t['verifier']))
addfile('history/boundary/control_archives/publication_receipt.json',transport)

# Exact thin source repair and completed independent delta; no native upgrade.
D=L/'p196-root105-fourth-selected-preparation-5c8c105226cc'
for name,expected in [('BThirteenNineElevenBoundary.lean','642bfc9895cd736d31fb7d53a1bbbba831285397'),('repair.json','bc2f9c6afea336f868b72d9dadb2991d30076e83'),('root_delta_review.json','a5f342944c615f62506670f5511dc5707b74b21a')]:
 p=D/'input/thin_clock_repair'/name;assert pin(p)['git_blob']==expected;addfile('pending/boundary_thin/clock_repair/'+name,p);KNOWN.add(expected)
thin_audit=D/'input/inherited_boundary/audits/BThirteenNineElevenBoundary.full2.audit.lean'
assert pin(thin_audit)['git_blob']=='470a6c7416af4210d4e3a2086206666fc06775f8'
addfile('pending/boundary_thin/clock_repair/BThirteenNineElevenBoundary.full2.audit.lean',thin_audit)

# 3779 freezes the old failure and source repair, not its later successful retry.
packet(L/'p196-root104-3779-control-publication-5c8c105226cc/remote_capsule.json','pending/3779/original_controls')
packet(L/'p196-3779-failed-evidence-5c8c105226cc/path_map.json','pending/3779/original_failure')
packet(L/'p196-root105-three-seven-seven-nine-scalar-repair-5c8c105226cc/remote_publication.json','pending/3779/scalar_repair')
packet(L/'p196-root105-3779-scalar-delta-review-5c8c105226cc/path_map.json','pending/3779/scalar_repair_peer')
for folder in ['p196-root104-3779-control-publication-5c8c105226cc','p196-root105-3779-scalar-delta-review-5c8c105226cc']:
 p=L/folder/'publication_receipt.json';addfile('pending/3779/publication/'+folder+'.json',p);KNOWN.add(pin(p)['git_blob'])

# Only the currently selected621 full4 source/audit/argument/plan packet.
six=L/'p196-root105-six-two-one-source-5c8c105226cc/remote_publication.json'
assert pin(six)['git_blob']=='3dd68bc63272bc335238df5789c37e0dd35cf752'
assert {Path(r['relative_path']).name for r in rows(six)}=={'BSixTwoOneObstruction.lean','BSixTwoOneObstruction.full4.audit.lean','dependency_plan.json','README.md'}
packet(six,'pending/621/source')

# A frozen, separately labeled D9 preparation snapshot. No final readiness claim.
snapshot=C/'root105_d9_snapshot';snapshot.mkdir(exist_ok=True)
drafts=['README.md','materialize_base.py','build_adapters.py','build_parent_compatibility.py','assemble_inputs.py',
        'prepare_recovery.py','preflight.py','seal_controls.py','adapter_derivation.json','materialization.json',
        'base_inventory_join.json','base_authority_checks.json','draft_adapter_checks.json','input/parent_repair_compatibility.json']
drafts += [str(p.relative_to(D)) for p in sorted((D/'controls').glob('*.py'))]
for name in drafts:
 p=D/name;q=snapshot/name;q.parent.mkdir(parents=True,exist_ok=True);body=p.read_bytes()
 if q.exists():assert q.read_bytes()==body
 else:q.write_bytes(body)
 addfile('pending/d9_preparation/'+name,q,True)
issue=C/'root105_issue_snapshot.md'
if not issue.exists():issue.write_bytes((C/'root105_current_issue.md').read_bytes())
addfile('coordination/root105_issue_snapshot.md',issue,True)
report=dict(schema='p196.root105.fixed29-checkpoint.v1',checkpoint_prefix='research/checkpoints/direct196-5c8c/root105',
 parent_commit='4f6c9cb847f87566adfac91531fe271a39b816b2',parent_tree='f58037e8d60ea81ff1a4f7a0890a7190431a1d18',
 accepted_modules=29,full_theorem_assertions=69,predicate_bodies=37,required_successful_original_actions=116,
 new_accepted_modules=['P196.Direct196Overflow.BSixFourteenFifteenFourth','P196.Direct196Overflow.BSixFourteenFifteenBoundary'],
 boundary_core_qualification='Four target gates accepted inside a partially failed two-target batch; no global completion and no thin acceptance imputed.',
 later3779_acceptance='Root reported later success after this29-module freeze. It is outside this checkpoint acceptance count and its actual retry outcome is not selected here.',
 source_only_scopes=['Boundary thin closed-clock repair','3779 scalar repair at this cutoff','621 full4','D9Selected preparation'],
 source_packets=SOURCES,source_only_d9_files=len(drafts),files=list(E.values()),raw_object_identifiers_are_logical=True,
 native_actions_by_assembler=0,accepted_provider_rebuilds=0,accepted_provider_replays=0,branch_ref_mutations=0,commit_creations=0,p196_status='UNDECIDED',
 issue_snapshot_qualification='The live coordination text is preserved as communication, not as an upgrade of the fixed acceptance boundary.')
(C/'root105_checkpoint_inventory.json').write_text(json.dumps(report,indent=2)+'\n')
for name,dest in [('root105_README.md','README.md'),('build_root105_checkpoint.py','reproduction/build_root105_checkpoint.py'),('root105_checkpoint_inventory.json','checkpoint_inventory.json')]:addfile(dest,C/name,True)
# All NEW bodies must be actual complete local UTF-8 files; no logical raw-object upload.
for blob,row in NEW.items():assert pin(Path(row['path']))==row and not row['path'].endswith('.olean')
(C/'root105_checkpoint_entries.json').write_text(json.dumps(list(E.values()),indent=2)+'\n')
(C/'root105_new_blobs.json').write_text(json.dumps([r for h,r in NEW.items() if h not in KNOWN],indent=2)+'\n')
print(json.dumps(dict(entries=len(E),unique_entry_blobs=len({e['sha'] for e in E.values()}),new_blobs=len([h for h in NEW if h not in KNOWN]),new_bytes=sum(r['bytes'] for h,r in NEW.items() if h not in KNOWN),freeze=[29,69,37,116],branch_ref_mutations=0,commit_creations=0),indent=2))
