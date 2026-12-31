from pathlib import Path
import json,hashlib
C=Path(__file__).resolve().parent;B=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc');L=Path('/workspace/library-files');E={};S={}
def pin(p):
 b=p.read_bytes();return dict(path=str(p),bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def add(dest,row,local=None):
 assert not dest.startswith('/') and '..' not in Path(dest).parts
 e=dict(path=dest,mode='100644',type='blob',sha=row['git_blob'])
 if dest in E:assert E[dest]==e
 E[dest]=e
 if local and Path(local).is_file():
  q=pin(Path(local));assert all(q[k]==row[k] for k in ['bytes','sha256','git_blob']),(dest,q,row);S.setdefault(q['git_blob'],q)
for tag in ['1616','1670','44','44_resume']:
 p=C/('checkpoint_capsule_'+tag+'.json');j=json.loads(p.read_text());root=Path(j['control_root'])
 for r in j['payloads']:add('accepted/'+tag+'/original_controls/'+r['relative_path'],r,root/r['relative_path'])
 add('accepted/'+tag+'/original_controls/capsule.json',pin(p),p)
contexts={'711':B/'root95-seven-eleven-tightening-native-modulo-v2','1616':B/'root95-sixteen-sixteen-unused-native-retry-v2','1670':B/'root95-sixteen-seven-unused-native-retry-v2','6911':B/'root96-six-nine-edge-native-v1','44':B/'root96-four-four-audit-only-v2'}
for tag,receipt in [('711','711_v2_acceptance_publication.json'),('1616','1616_v2_acceptance_publication.json'),('1670','1670_v2_acceptance_publication.json'),('6911','6911_acceptance_publication.json'),('44','44_acceptance_publication.json')]:
 p=C/receipt;j=json.loads(p.read_text())
 for r in j.get('files',j.get('payloads')):
  f=Path(r['path']);rel=str(f.relative_to(contexts[tag])) if f.is_relative_to(contexts[tag]) else 'external/'+f.parent.name+'/'+f.name
  add('accepted/'+tag+'/evidence/'+rel,r,f)
 add('accepted/'+tag+'/publication_receipt.json',pin(p),p)
w=contexts['711'];config=json.loads((w/'config.json').read_text())
for k in ['source','audit']:add('accepted/711/'+Path(config[k]['path']).name,config[k],config[k]['path'])
for n in ['input/dependency_plan.json','peer_binding.json']:
 p=w/n
 if p.exists():add('accepted/711/'+n,pin(p),p)
w=contexts['6911'];m=json.loads((w/'capsule_manifest.json').read_text())
for r in m['files']:add('accepted/6911/controls/'+r['path'],r,w/r['path'])
for n in ['capsule_manifest.json','cloud_controls_map.json']:add('accepted/6911/controls/'+n,pin(w/n),w/n)
w=L/'p196-root96-four-four-audit-repair-5c8c105226cc'
for r in json.loads((w/'publication_rows.json').read_text()):add('accepted/44/audit_repair/'+Path(r['path']).name,r,r['path'])
w=L/'p196-root95-fifteen-eight-sixteen-sixteen-review-5c8c105226cc';m=json.loads((w/'input/packet_map.json').read_text())
for r in m['payloads']:add('pending/composition/source_packet/'+r['path'],r,w/'input'/r['path'])
add('pending/composition/source_packet/packet_map.json',pin(w/'input/packet_map.json'),w/'input/packet_map.json')
m=json.loads((w/'peer_map.json').read_text())
for r in m['payloads']:add('pending/composition/peer/'+r['path'],r,w/r['path'])
add('pending/composition/peer/peer_map.json',pin(w/'peer_map.json'),w/'peer_map.json')
for n in ['accepted15_active_two.md','publication_assistance_updated.md','checkpoint_tree_receipt.json']:
 p=C/n;add('coordination/'+n,pin(p),p)
E['prior/root95']=dict(path='prior/root95',mode='040000',type='tree',sha='87f47ba66136d2446ad5f778aeeb30cc729f3224')
report=dict(schema='p196.root96.actual-work-checkpoint.v1',accepted_modules=15,public_theorems=35,predicate_bodies=18,required_successful_actions=60,prior_checkpoint_commit='cfd027984df5536ee231e26e918235937c9757d5',prior_checkpoint_tree='855802c17998c5c9d6d85ea25862c3bed6807c07',pending=['composition129/130 source reviewed, native preparation active','89414 bridge assigned to issue_frontier; no theorem acceptance yet'],canonical_build_admission=False,branch_ref_mutations=0,p196_status='UNDECIDED',files=list(E.values()),local_source_pins=list(S.values()))
(C/'root96_checkpoint_entries.json').write_text(json.dumps(list(E.values()),indent=2)+'\n');(C/'root96_checkpoint_inventory.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'entries':len(E),'unique_local_blobs':len(S),'bytes':sum(x['bytes'] for x in S.values())},indent=2))
