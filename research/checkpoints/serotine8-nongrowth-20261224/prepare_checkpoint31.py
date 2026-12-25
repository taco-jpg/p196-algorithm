#!/usr/bin/env python3
"""Publish actual source work while the existing selective run continues."""
import hashlib
import json
from pathlib import Path

CP = Path(__file__).resolve().parent
ROOT = CP.parents[2]
DRAFT = CP/'draft'
STAGE = CP/'standalone_oddcount_staging'
rows = {}

def pin(raw):
    return dict(bytes=len(raw),sha256=hashlib.sha256(raw).hexdigest(),
        git_blob=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest())

def add(path):
    raw=path.read_bytes(); rel=path.relative_to(ROOT).as_posix()
    rows[rel]=dict(path=rel,mode='100644',type='blob',content=raw.decode(),**pin(raw))

control=json.loads((STAGE/'packet/control.json').read_text())
assert control['root_review']['approved'] is False
preparation=json.loads((STAGE/'preflight/evidence/preparation.json').read_text())
assert preparation['snapshot_file_count']==827 and preparation['native_processes']==0
for q in sorted(STAGE.iterdir()):
    if q.is_file() and q.suffix in {'.json','.py','.patch','.yml'}:
        add(q)
add(STAGE/'preflight/evidence/preparation.json')
for q in sorted((STAGE/'packet').rglob('*')):
    if not q.is_file():continue
    rel=q.relative_to(STAGE/'packet').as_posix()
    if rel=='control.json' or rel in {'gate.py','publish_receipt.py','ImportedExpandedAudit.lean'} or rel.startswith('sources/'):
        add(q)
    else:
        actual=pin(q.read_bytes()); expected=control['packet_files'][rel]
        assert actual==expected
        dest=q.relative_to(ROOT).as_posix()
        rows[dest]=dict(path=dest,mode='100644',type='blob',sha=actual['git_blob'])

names=[
 'TwoIncoming1110Prefix.lean.txt','TwoIncoming1110Prefix.audit.lean.txt',
 'TwoIncoming1110Prefix.data.json','TwoIncoming1110Prefix.proof-notes.json',
 'Actual196TwoIncomingPrefix.lean.txt','Actual196TwoIncomingPrefix.audit.lean.txt',
 'Actual196TwoIncomingPrefix.proof-notes.json',
 'check_fifth_two.py','fifth_two_inverse_evaluation.json',
 'check_fifth_three_control.py','fifth_three_control_4909006410.json',
 'FifthThreeFailedSharpnessControl.lean.txt','check_forward_fifth.py',
 'forward_fifth_152_rows.json','Original1110FifthScalar.lean.txt',
 'Original1110FifthScalar.audit.lean.txt']
for n in names:add(DRAFT/n)
for directory in ['two_incoming_v1','actual196_twoincoming_v1']:
    for q in sorted((DRAFT/directory).rglob('*')):
        if q.is_file():add(q)
for q in sorted(DRAFT.glob('*TwoIncoming*review*.json')):
    add(q)
add(CP/'standalone_oddblock_staging/performance_audit/generic_clock_reuse.invariant-review.json')

c=json.loads((CP/'CONTINUATION_30.json').read_text())
c.update(schema='serotine8-original196-continuation-v31',
    source_parent='ba257319ffd6c0e36bb02d1e5b0cd93313126e48',
    source_parent_tree='aed85ec7c477b7dea908331c0f7ad37fcdb69a0f',
    latest_serotine_cursor=5384)
c['selective_oddblock_retry'].update(status='ACTUAL_RUN_IN_PROGRESS_NO_NEW_ACCEPTANCE',
    source_commit='ba257319ffd6c0e36bb02d1e5b0cd93313126e48',run=51689181277,job=159783129746,
    observed_stage='One repaired witness build and same-object replay with unchanged four-type audit',
    actual_stage_subprocess='UNKNOWN_UNTIL_ORIGINAL_RECEIPT_INTAKE',
    current_failure_diagnosis='No new failure observed. Generic-clock factoring is already present in the7235-byte active source; do not implement or claim that same repair again.')
c['pending_global_odd_count']['inactive_packet'].update(
    preparation_executed=True,actual_preparation=pin((STAGE/'preflight/evidence/preparation.json').read_bytes()),
    independent_release_review=pin((STAGE/'independent_release_review.json').read_bytes()),
    status='Full source/controller review and one data-only preparation passed:827 snapshots,86 originals/172 bindings,native0. Root release remains false; no active workflow update or new run.')
c['pending_two_actual_edges']=dict(
    status='COMPLETE_V2_SOURCE_NATIVE_PENDING',
    scope='Two source modules, three public endpoints; every original v1 source/audit/review is retained.',
    general='For one admissible p,U, let q=nextColumns pU and L=nextWidth pU. If the second actual width>=5 and second actual first4 coefficients=[18,1,1,1], then its fifth>=3.',
    literal='Original witness public type unchanged:807301->911009, complete profiles,1110/firstpal4 and no ANY-width two-edge actual predecessor.',
    actual196='For canonical orbit196(t) of widthL>=5 and its full profile r with first4=[18,1,1,1], r4>=3. No extra time, grammar, or carry premise. Accepted width-time bound derives t>=3; iterPairs_representation2 retains actual t-2 and both computed widths.',
    new_fifth2_inverse='One fresh fixed evaluation gave noOverflowPred[18,1,1,1,2]00=[[9,0,10,10,0]]. The existing inverse0 and inverse1 facts are reused. The exact new finite Lean certificate is pending.',
    reviews='V1 source review6d1e0719 applies only to preserved cd326059 source. V2 source and actual196 consumer reviews are being finalized separately; no source review is native acceptance.',
    pins={n:pin((DRAFT/n).read_bytes()) for n in names[:7]},
    coordination_events=[5292,5397,5414])
c['pending_forward_fifth_support']=dict(
    status='COMPUTATIONAL_152_ROW_TABLE_AND_COMPLETE_SCALAR_SOURCE_NATIVE_PENDING',
    source='Accepted ActualPrefix12ab93f4 forwardPrefix function, no new inverse or forward transition model.',
    finite_scope='a:Fin19 and three inner carry bits:152 local rows, evaluated once. No seeds/widths searched; no old table recomputed.',
    allowed=[0,1,2,7,8,9,10,11,16,17,18], excluded=[3,4,5,6,12,13,14,15],
    combined_with_pending_incoming_bound=[7,8,9,10,11,16,17,18],
    pins={n:pin((DRAFT/n).read_bytes()) for n in names[12:]},
    actual_table_facts='All rows have three outer carries1 and third-output first4=[1,1,3,7]. Consequently checking only the fifth<=9 is identical to the saved whole-prefix-low filter.',
    physical_obligation='Bind each bit via accepted actual_forwardPrefix to its own actual computed word and width, then obtain final low coefficient from the accepted nongrowing-palindrome API. Do not treat independent finite ports as actual history.',
    coordination_event=5452)
c['failed_fifth_three_sharpness']=dict(
    status='REJECTED_FOR_INTENDED_ORIGINAL1110_USE',
    input=4909006410, ordinary_orbit=[4909006410,5055015504,9110121009,18111331128,100224642309,1003471064310,1138072807311],
    result='Clock001110 holds but all seven rows are nonpalindromic and divisible3. This does not establish sharpness within the original196 hypotheses.',
    pins={n:pin((DRAFT/n).read_bytes()) for n in names[9:12]},
    lean='Complete excluded finite Lean example exists, native pending; not in an accepted source tree.',
    coordination_events=[5420,5442])
c['checkpoint_publication_policy']='Immutable source/data carrier only; active selective run remains unchanged. Preserve every original result/failure. Do not re-evaluate saved finite inputs. No main or active branch mutation is part of this checkpoint.'
(CP/'CONTINUATION_31.json').write_text(json.dumps(c,indent=2,sort_keys=True)+'\n')
add(CP/'CONTINUATION_31.json');add(Path(__file__))
payload=CP/'checkpoint31_publication_payload.json'
payload.write_text(json.dumps(list(rows.values()),ensure_ascii=False))
print(json.dumps(dict(rows=len(rows),payload=pin(payload.read_bytes()),continuation=pin((CP/'CONTINUATION_31.json').read_bytes()))))
