"""Prepare owned source-only inputs; no proof/native action or parent promotion."""
from pathlib import Path
import hashlib,json
BASE=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc')
W=BASE/'root106-three-three-five-native-v1'
O=BASE/'root105-six-two-one-native-v1'
A=Path('/workspace/library-files/p196-root106-three-three-five-source-5c8c105226cc')
Q=Path('/workspace/library-files/p196-root106-three-three-five-review-5c8c105226cc')
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def norm(p):return dict(bytes=p['bytes'],sha256=p['sha256'],git_blob=p.get('git_blob',p.get('blob')))
def copy(p,q,wanted=None):
 b=p.read_bytes()
 if wanted is not None:assert dig(b)==norm(wanted),(p,'pin')
 q.parent.mkdir(parents=True,exist_ok=True)
 if q.exists():assert q.read_bytes()==b,(q,'changed')
 else:q.write_bytes(b)
 return dict(relative_path=str(q.relative_to(W)),**dig(b))
assert not (W/'controls/config.json').exists() and not (W/'stage').exists(),'fresh seed only'
assert dig((O/'controls/manifest.json').read_bytes())['sha256']=='9baf3c8cfc1dc70a9b8de822ecf351da6c3d0064bd5e8ff84055eefeb3c9fbf4'
W.mkdir(parents=True,exist_ok=True)
rows=[]
am=json.loads((A/'remote_publication.json').read_bytes())
assert dig((A/'remote_publication.json').read_bytes())['git_blob']=='2f51c28e04183a9a6b99094ed6eb720390755aec'
for f in am['files']:rows.append(copy(A/f['relative_path'],W/'input/source_packet'/f['relative_path'],f))
rows.append(copy(A/'remote_publication.json',W/'input/source_packet/remote_publication.json'))
rows.append(copy(A/'dependency_plan.json',W/'input/source_plan.selected.json'))
qm=json.loads((Q/'path_map.json').read_bytes())
assert dig((Q/'path_map.json').read_bytes())['git_blob']=='85db0dde1a8e3ccd97bfe250f97baccfdc66fc3b'
assert (qm['passed'],qm['failed'],qm['assessment_count'],qm['unresolved_findings'])==(463,0,24,0)
for f in qm['files']:rows.append(copy(Q/f['relative_path'],W/'peers/independent'/f['relative_path'],f))
rows.append(copy(Q/'path_map.json',W/'peers/independent/path_map.json'))
rows.append(copy(Q/'remote_publication_receipt.json',W/'peers/independent/remote_publication_receipt.json'))
refs={'controls/common.py':'common.original.py','controls/common.template.py':'common.template.original.py',
 'controls/run_six_two_one.py':'runner.original.py','controls/provider_authority.py':'provider_authority.original.py',
 'controls/source_peer.py':'source_peer.original.py','prepare_recovery.py':'prepare_recovery.original.py',
 'preflight.py':'preflight.original.py','seal_controls.py':'seal_controls.original.py',
 'controls/config.json':'parent_config.original.json','controls/manifest.json':'parent_manifest.original.json',
 'input/providers.json':'parent_providers.original.json'}
for p,q in refs.items():rows.append(copy(O/p,W/'reference'/q))
rows.append(copy(O/'controls/reference_gate_utility.py',W/'controls/reference_gate_utility.py'))
record=dict(schema='p196.335.source-only-owned-seed.v1',status='WAITING_EXACT621_ACTUAL_ACCEPTANCE',control_root=str(W),
 original621_root=str(O),source='92d5a2360e4a6c0c98270ff6ddb201256ad236eb',audit='ec1aad24fd0a5b289bdf7d6818b16f4730008c1c',
 source_peer='85db0dde1a8e3ccd97bfe250f97baccfdc66fc3b',parent_source='c3c669cf0e0784cdb4a8ef49f1d8a680bfd3658d',
 parent_audit='5c31c07e1630108a2e4803d7d5d40156b11f2a0d',files=rows,native_actions=0,provider_rebuilds=0,provider_replays=0)
b=(json.dumps(record,indent=2,ensure_ascii=False)+'\n').encode();p=W/'seed_inputs.json'
if p.exists():assert p.read_bytes()==b
else:p.write_bytes(b)
print(json.dumps(dict(status=record['status'],files=len(rows),seed=dig(b),control_root=str(W))))
