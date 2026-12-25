"""Copy only UTF-8 metadata/source evidence; no objects, intake or proof calls."""
from pathlib import Path
import hashlib,json
HERE=Path(__file__).resolve().parent; PROV=HERE.parent
TERM=PROV/'completion23_terminal_51701830893'
ROOT=PROV/'completion23_root_terminal'
sha=lambda b:hashlib.sha256(b).hexdigest()
enc=lambda j:(json.dumps(j,indent=2,sort_keys=True,ensure_ascii=False)+'\n').encode()
def copy(source,target,pin):
    b=source.read_bytes(); b.decode('utf-8'); assert sha(b)==pin,(source,sha(b),pin)
    target.parent.mkdir(parents=True,exist_ok=True)
    if target.exists(): assert target.read_bytes()==b,str(target)
    else: target.write_bytes(b)
    return b
corepin='bf74f3f68e72b78098d356a1d29288ca2ca94ff83902f8f65c540a2f4ebfa405'
bindpin='893f9a5e2bd720c1625cb2d515b9b3de1c09772a6fa32a10578b3ff5490aa2cd'
gatepin='f98cb3937009cd83001e59d6e8ceec6763bbf4ff0452f6c807713eed8939ea4b'
context=HERE/'inputs/context'
core=copy(TERM/'accepted352_core.json',context/'accepted352_core.json',corepin)
copy(TERM/'completion23_original_bindings.json',context/'completion23_original_bindings.json',bindpin)
gate=json.loads(copy(ROOT/'original_gate.json',context/'completion23_gate.json',gatepin))
library=(TERM/'library_preservation_receipt.json').read_bytes(); library.decode('utf-8')
copy(TERM/'library_preservation_receipt.json',context/'accepted15_library_preservation_receipt.json',sha(library))
root_review=(ROOT/'root_review.json').read_bytes(); metadata=json.loads(root_review)
copy(ROOT/'root_review.json',context/'root_original_evidence_review.json',sha(root_review))
rawreceipts=json.loads((ROOT/'original_full_receipts.json').read_bytes())
for record in gate['targets']:
    if record['status']!='FAILED_NOT_ACCEPTED': continue
    short=record['module'].split('.')[-1]; src=TERM/'failures'/short; dst=HERE/'inputs/failures23'/short
    receipt=copy(src/'receipt.json',dst/'receipt.json',record['builder_receipt_sha256']); r=json.loads(receipt)
    matches=[a for a in rawreceipts if a['json'].get('module')==record['module']]
    assert len(matches)==1 and matches[0]['raw'].encode()==receipt
    assert r['source_sha256']==record['source_sha256'] and not r['passed']
    copy(src/'source.lean',dst/'source.lean',r['source_sha256'])
    step=next(a for a in r['steps'] if a['name']=='compile')
    copy(src/'compile.log',dst/'compile.log',step['log_sha256'])
binding={'schema':'p196-completion24-source-context-binding/v1','accepted352_core_sha256':corepin,
    'completion23_original_bindings_sha256':bindpin,'original_gate_sha256':gatepin,
    'accepted15_library_preservation_receipt_sha256':sha(library),
    'root_original_evidence_review_sha256':sha(root_review),
    'original_run':metadata['original_run'],'original_job':metadata['original_job'],
    'original_artifact':metadata['original_artifact'],'original_artifact_sha256':metadata['original_artifact_sha256'],
    'new_original_passes':15,'new_original_endpoint_audits':33,'original_failed':4,'original_blocked':12,
    'whole_original_gate_passed':False,'compiler_calls':0,'checker_calls':0,'intake_calls':0,'downloads':0}
(HERE/'context_binding.json').write_bytes(enc(binding))
print(json.dumps({'accepted_pairs':len(json.loads(core)['pairs']),'failed_histories_staged':4,
    'context_binding_sha256':sha(enc(binding)),'proof_execution':False},indent=2))
