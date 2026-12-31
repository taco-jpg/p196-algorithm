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
p=C/'checkpoint_capsule_composition.json';j=json.loads(p.read_bytes());w=Path(j['control_root'])
for r in j['payloads']:add('accepted/composition/original_controls/'+r['relative_path'],r,w/r['relative_path'])
add('accepted/composition/original_controls/capsule.json',pin(p),p)
p=C/'composition_acceptance_publication.json';j=json.loads(p.read_bytes())
for r in j['payloads']:
 f=Path(r['path']);rel=str(f.relative_to(w)) if f.is_relative_to(w) else 'external/'+f.parent.name+'/'+f.name
 add('accepted/composition/evidence/'+rel,r,f)
add('accepted/composition/publication_receipt.json',pin(p),p)
w=L/'p196-root96-thirteen-zero-two-source-5c8c105226cc'
for name in ['BThirteenZeroTwoExclusion.lean','BThirteenZeroTwoExclusion.full3.audit.lean','dependency_plan.json','author_checks.json','publication_receipt.json']:
 p=w/name;add('pending/thirteen-zero-two/'+name,pin(p),p)
p=C/'checkpoint_packet_89414.json';j=json.loads(p.read_bytes())
for r in j['files']:add('pending/eight-nine-four-fourteen/'+r['path'],r)
add('pending/eight-nine-four-fourteen/packet_map.json',pin(p),p)
for name in ['accepted16_active_two.md','root96_published.json']:
 p=C/name;add('coordination/'+name,pin(p),p)
report=dict(schema='p196.root97.actual-work-checkpoint.v1',parent_commit='e0c06423a07ca9cc7aba93bcf3cb64fb9e68a000',parent_tree='78ba792ad51c316b3caa94a6837df4c896228fe9',accepted_modules=16,public_theorems=37,predicate_bodies=20,required_successful_actions=64,new_acceptance='P196.Direct196Overflow.BFifteenEightSixteenSixteenReturn',pending={'1302':'complete source/full3 audit/127-provider plan; independent peer and native preparation active','89414':'complete standalone exclusion and full SAME6911/12 attachment; independent peer active, two accepted CP162 objects require exact restoration'},canonical_build_admission=False,branch_ref_mutations=0,p196_status='UNDECIDED',files=list(E.values()),local_source_pins=list(S.values()))
(C/'root97_checkpoint_inventory.json').write_text(json.dumps(report,indent=2)+'\n')
for name,dest in [('root97_README.md','README.md'),('build_root97_checkpoint.py','reproduction/build_root97_checkpoint.py'),('root97_checkpoint_inventory.json','checkpoint_inventory.json')]:
 p=C/name;add(dest,pin(p),p)
(C/'root97_checkpoint_entries.json').write_text(json.dumps(list(E.values()),indent=2)+'\n')
(C/'root97_local_blobs.json').write_text(json.dumps(list(S.values()),indent=2)+'\n')
print(json.dumps(dict(entries=len(E),unique_local_blobs=len(S),bytes=sum(x['bytes'] for x in S.values())),indent=2))
