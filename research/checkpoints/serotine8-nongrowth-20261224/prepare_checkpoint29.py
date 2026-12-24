#!/usr/bin/env python3
"""Preserve original failed native evidence and actual incomplete sources."""
import hashlib
import json
from pathlib import Path

CP=Path(__file__).resolve().parent
ROOT=CP.parents[2]
FAILED=CP/'standalone_oddblock_staging/native_failure_01'

def pin(raw):
    return dict(bytes=len(raw),sha256=hashlib.sha256(raw).hexdigest(),
        git_blob=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest())

intake=json.loads((FAILED/'artifact_intake.json').read_text())
assert not intake['cohort_accepted'] and not intake['expanded_audit_executed']
assert intake['actual_native_processes']==5
assert intake['passed_compilations']==2 and intake['passed_official_replays']==2
assert intake['failed_stage']['exit_code']==124
old=json.loads((CP/'CONTINUATION_28.json').read_text())
old.update(schema='serotine8-original196-continuation-v29',
    source_parent='b7e3b5c86259b046b575734ebb86f93b6abc9aa5',
    source_parent_tree='2754d62dd6cbe85a3b6fd71dd918367080001f1b')
old['active_oddblock_verification']=dict(
    status='FAILED_NO_COHORT_ACCEPTANCE',source_commit='c6a940f1a9061e8708ffe4574c0c6a091697019a',
    run=51684199606,job=159766662734,artifact=17808792532,
    artifact_bytes=27202207,artifact_sha256='02ef93988472871b692880292f9fdbc82c70286526c364fd36961dfd48d0673d',
    artifact_members=305,original_dependency_pairs_verified=86,
    completed_modules=intake['passed_bindings'],native_processes=5,old_native=0,
    failed_stage=intake['failed_stage'],actual_failed_declaration='UNKNOWN_EMPTY_ORIGINAL_LOG',
    expanded_audit_executed=False,
    portable_partial_two_cache=pin((FAILED/'original_partial_two_module_cache.tar.gz').read_bytes()),
    portable_partial_two_manifest=pin((FAILED/'original_partial_two_module_cache_manifest.json').read_bytes()),
    intake=pin((FAILED/'artifact_intake.json').read_bytes()),
    exact_job_log=pin((FAILED/'original_job.log').read_bytes()),
    proposed_recovery='Reuse only the exact original two compile/replay products with full original receipts. Compile/replay only the same-statement repaired witness, then execute unchanged full4 imported type/axiom audit. Three fresh processes, zero old imports native, fixed resource limits. Explicit original partial-reuse controller is being prepared; no approval/activation yet.',
    source_repair='Structural private hclock composition reuses accepted carry/emission APIs. The exact stalled declaration is unknown; the repair removes an inspected nested closed-normalization cost without claiming it was the measured cause.')
new_names=[
 'NongrowthOddCountParity.lean.txt','NongrowthOddCountParity.audit.lean.txt',
 'NongrowthOddCountParity.source-notes.json','Actual1110OddCount.lean.txt',
 'Actual1110OddCount.audit.lean.txt','Original1110NoncontiguousWitness.lean.txt',
 'Original1110NoncontiguousWitness.audit.lean.txt','Original1110NoncontiguousWitness.structural-clock-review.json',
 'OddCountCohort.invariant-review.json','Original1110EvenParityNonimage.lean.txt',
 'Original1110EvenParityNonimage.audit.lean.txt','Original1110EvenParityNonimage.data.json',
 'Original1110EvenParityNonimage.proof-notes.json']
old['pending_global_odd_count']['source_pins']={n:pin((CP/'draft'/n).read_bytes()) for n in new_names[:9]}
old['pending_global_odd_count']['independent_review']='Final core/consumer/witness full intended-type/API/physical review49cfd405 passed after replacing unavailable norm_num with Std-only simpa. New core/audit explicitly disable asynchronous elaboration. All source is still native pending.'
old['pending_global_odd_count']['source_history']='Original6000 and structural8136 witness revisions remain in checkpoint28 ancestry; final8208 changes only the private Std-only carry proof. Public statement and audit unchanged.'
old['pending_even_parity_nonimage']=dict(
    status='COMPLETE_INACTIVE_SOURCE_NATIVE_PENDING',modules=1,endpoints=2,
    public_endpoints=['Direct196Nongrowth.actual_image_not_prefix_18_1_1_1_0',
      'Direct196Nongrowth.original1110_even_halfcount_nonimage_witness'],
    source_pins={n:pin((CP/'draft'/n).read_bytes()) for n in new_names[9:]},
    statement='A complete actual successor of physical width at least5 cannot begin[18,1,1,1,0]. The literal911100100009 has width12 profile[18,1,1,1,0,1,1,0,1,1,1,18], actual1110/firstpal4, mod11=0,mod9=4,no9 and even half-count4, but no admissible predecessor at ANY width.',
    reuse='Accepted SevenColumnProjection.actual_noOverflow and SevenColumn.NoOverflow.mem_noOverflowPred; one finite evaluation noOverflowPred[18,1,1,1,0]00=[]; no new inverse automaton.',
    actual_single_literal_orbit=[911100100009,1811101101128,10022112112309,100343233234310,113775565577311],
    significance='Even half-count is necessary but not sufficient for actual image realizability. This supplies a concrete excluded Original1110 class passing the previous parity condition.',
    independent_review='Requested; source review not yet complete at this checkpoint.',
    dependency_status='Uses the new count definition from the still-pending oddcount cohort; no acceptance is inherited.',
    native_processes=0,claim='No original196 membership or global P196 verdict.')
old['peer_mathematical_dependencies']['researcher11']='Exact current k4 non9-evenwidth caller question5159 is pending.'
old['latest_coordination_events']=dict(global_source_checkpoint=5152,actual_k4_caller_question=5159,
    even_parity_zero_gate_scope=5187,actual_original_failure=5215)
old['checkpoint_publication_policy']='Immutable data/source carrier only. No active branch or main update; exact original failed sources and successful partial products remain in ancestry. Retry activation requires full source/controller review and root approval.'
(CP/'CONTINUATION_29.json').write_text(json.dumps(old,indent=2,sort_keys=True)+'\n')

rows={}
def add(p):
    raw=p.read_bytes();rel=p.relative_to(ROOT).as_posix()
    rows[rel]=dict(path=rel,mode='100644',type='blob',content=raw.decode(),**pin(raw))
for p in FAILED.iterdir():
    if p.suffix in {'.json','.py','.log'}:add(p)
for n in new_names:add(CP/'draft'/n)
perf=CP/'standalone_oddblock_staging/performance_audit'
for n in ['Original1110OddBlockWitness_structural_clock_std.lean.txt',
          'Original1110OddBlockWitness_structural_clock_std.frontier-review.json',
          'Original1110OddBlockWitness_structural_clock.frontier-review.json',
          'hclock_std_repair.diff']:
    add(perf/n)
add(CP/'CONTINUATION_29.json');add(Path(__file__))
p=FAILED/'original_partial_two_module_cache.tar.gz';raw=p.read_bytes();pins=pin(raw)
assert pins['git_blob']=='731edc7c90f833dcb0763334ad2cafbcf2c66f48'
rows[p.relative_to(ROOT).as_posix()]=dict(path=p.relative_to(ROOT).as_posix(),mode='100644',type='blob',sha=pins['git_blob'],**pins)
out=CP/'checkpoint29_publication_payload.json';out.write_text(json.dumps(list(rows.values()),ensure_ascii=False))
print(json.dumps(dict(rows=len(rows),payload=pin(out.read_bytes()),continuation=pin((CP/'CONTINUATION_29.json').read_bytes()))))
