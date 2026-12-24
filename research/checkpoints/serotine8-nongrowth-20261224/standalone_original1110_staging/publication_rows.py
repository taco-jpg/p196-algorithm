#!/usr/bin/env python3
"""Serialize exact reviewed source/checkpoint leaves for the existing publisher.
Only existing immutable Git objects are reused by SHA; new text is carried whole.
No network, native proof tool, ref mutation, or external publication occurs here.
"""
import hashlib,json
from pathlib import Path
HERE=Path(__file__).resolve().parent
CP=HERE.parent
ROOT=CP.parents[2]
PACKET=HERE/'packet'

def pin(raw):
    return {'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),
      'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}

old=json.loads((CP/'standalone1110_staging/packet/control.json').read_text())
known={v['git_blob'] for v in old['packet_files'].values()}
known.update({'bb0bff1df95b554acf954a84ab94cfbdf3c7251c',
 'e9af793681ac1d230bf33e73b29c19d76dd4ff16'})
known.add(pin((PACKET/'bundles/original0110/accepted_new_module_cache_manifest.json').read_bytes())['git_blob'])
rows=[]
def add(p,path=None):
    raw=p.read_bytes();identity=pin(raw)
    row={'path':path or p.relative_to(ROOT).as_posix(),'mode':'100644','type':'blob',**identity}
    if identity['git_blob'] in known:
        row['sha']=identity['git_blob']
    else:
        row['content']=raw.decode('utf-8')
    rows.append(row)

for p in sorted(PACKET.rglob('*')):
    if p.is_file():add(p)
for name in ['assemble_packet.py','publication_rows.py','assembly_review.json',
             'original82_intake.json','original_archives.json','prepare_original82_pool.py']:
    add(HERE/name)
for name in ['controller_review.json','root_final_review.json']:
    add(HERE/name)
for name in ['control.json','workflow.yml']:
    add(HERE/'pre_release'/name)
add(HERE/'preflight/evidence/preparation.json')
add(HERE/'workflow.yml')
add(HERE/'workflow.yml','.github/workflows/research-serotine8-nongrowth-overflow.yml')

draft_names=['OriginalOverflowNineRuns.lean.txt','OriginalOverflowNineRunsAudit.lean.txt',
 'OriginalOverflowNineRunsReview.json','Original1110Grammar.lean.txt',
 'Original1110GrammarAudit.lean.txt','Original1110Grammar.proof-notes.json',
 'Original1110Canonical.lean.txt','OriginalFourStepLanguages.lean.txt',
 'Original1110Expanded.audit.lean.txt','Original1110ExpandedAuditReview.json',
 'Original1110Pullback.frontier-review.json','Incoming1110ParityReuseAudit.json']
for name in draft_names:add(CP/'draft'/name)

intake=CP/'standalone1110_staging/accepted_native_01'
for name in ['artifact_intake.json','intake_accepted_evidence.py','root_raw_evidence_review.json',
             'root_observed_result.json','original_job.log']:
    add(intake/name)
for row in json.loads((intake/'additive_publication_payload.json').read_text())['rows']:
    if row['path'] not in {r['path'] for r in rows}:
        add(ROOT/row['path'])
add(CP/'CONTINUATION_25.json')
add(ROOT/'reports/research/Direct196Incoming1110/README.md')

assert len(rows)==len({r['path'] for r in rows})
print(json.dumps(rows,ensure_ascii=False))
