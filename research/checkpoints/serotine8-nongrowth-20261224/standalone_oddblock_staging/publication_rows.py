#!/usr/bin/env python3
"""Prepare exact candidate tree leaves; never execute proofs or publish refs."""
import hashlib
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
CP=HERE.parent
ROOT=CP.parents[2]
PACKET=HERE/'packet'

def pin(raw):
    return {'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),
        'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}

known=set()
for name in ['standalone_original1110_staging/publication_payload.json',
             'checkpoint26_publication_payload.json']:
    for row in json.loads((CP/name).read_text()):known.add(row['git_blob'])
known.update(['e1c1ee1e3ecd946caeafb5eb408a66078195b52f',
    '29d2447da8ba5b972e6eaeb63e53841cb5ce63a9',
    '91d6d3088a5d04622c55e754223adc0fbb3e05db'])
rows=[]
def add(path,dest=None):
    raw=path.read_bytes(); identity=pin(raw)
    row={'path':dest or path.relative_to(ROOT).as_posix(),
        'mode':'100644','type':'blob',**identity}
    if identity['git_blob'] in known:
        row['sha']=identity['git_blob']
    else:
        row['content']=raw.decode('utf-8')
    rows.append(row)

control=json.loads((PACKET/'control.json').read_text())
assert control['root_review']['approved'] is True
assert (control['new_module_count'],control['new_endpoint_count'],
    control['original_module_count'],control['planned_native_processes'])==(3,4,86,7)
assert control['required_source_ancestor']=='6d7a34dc97ec7081c01abb2371893c2331b66d21'
for path in sorted(PACKET.rglob('*')):
    if path.is_file():add(path)
for name in ['assemble_packet.py','approve_candidate.py','publication_rows.py','assembly_review.json',
    'controller_adaptation.json','controller_scope_diff.patch','controller_review.json',
    'packet_inventory.json',
    'root_final_review.json','original86_intake.json','original_archives.json',
    'prepare_original86_pool.py','preflight/evidence/preparation.json',
    'pre_release/control.json','pre_release/workflow.yml','workflow.yml']:
    add(HERE/name)
add(HERE/'workflow.yml','.github/workflows/research-serotine8-nongrowth-overflow.yml')
for name in ['NongrowthOddBlockModFour.lean.txt','NongrowthOddBlockModFour.audit.lean.txt',
    'NongrowthOddBlockModFour.proof-notes.json','NongrowthOddBlockModFour.frontier-review.json',
    'Original1110ImageOddBlock.lean.txt','Original1110ImageOddBlock.audit.lean.txt',
    'Original1110OddBlockWitness.lean.txt','Original1110OddBlockWitness.audit.lean.txt',
    'Original1110OddBlockWitness.frontier-review.json','Original1110Central22Design.json',
    'OddBlockExpanded.audit.lean.txt','NongrowthOddBlockOrientationReuseAudit.json']:
    add(CP/'draft'/name)
add(CP/'CONTINUATION_27.json')
assert len(rows)==len({row['path'] for row in rows})
out=HERE/'publication_payload.json'
out.write_text(json.dumps(rows,ensure_ascii=False))
print(json.dumps({'status':'FROZEN_CANDIDATE_SERIALIZED_NO_NATIVE',
    'rows':len(rows),'old_blob_reuses':sum('sha' in r for r in rows),
    'new_text_leaves':sum('content' in r for r in rows),'payload':pin(out.read_bytes())}))
