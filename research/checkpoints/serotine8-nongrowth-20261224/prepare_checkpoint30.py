#!/usr/bin/env python3
"""Freeze the reviewed three-process retry without running native proof work."""
import hashlib
import json
from pathlib import Path

CP = Path(__file__).resolve().parent
ROOT = CP.parents[2]
STAGE = CP / 'standalone_oddblock_retry_staging'

def pin(raw):
    return dict(bytes=len(raw), sha256=hashlib.sha256(raw).hexdigest(),
        git_blob=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest())

review = json.loads((STAGE/'root_final_review.json').read_text())
control = json.loads((STAGE/'packet/control.json').read_text())
assert control['root_review']['approved'] is True
assert pin((STAGE/'packet/control.json').read_bytes()) == review['approved_control']
assert pin((STAGE/'workflow.yml').read_bytes()) == review['approved_workflow']
assert control['planned_native_processes'] == 3
assert control['partial_reused_module_count'] == 2
assert control['fresh_module_count'] == 1

c = json.loads((CP/'CONTINUATION_29.json').read_text())
c.update(schema='serotine8-original196-continuation-v30',
    source_parent='5269c31e0929274c237943d59f5572deca43859f',
    source_parent_tree='adc360004f88205dd96aaca3299641cdb55a2d4f',
    latest_serotine_cursor=5348)
c['selective_oddblock_retry'] = dict(
    status='REVIEWED_FROZEN_CANDIDATE_NOT_YET_ACTIVATED',
    original_failure_checkpoint=c['source_parent'],
    original_source='c6a940f1a9061e8708ffe4574c0c6a091697019a',
    original_run=51684199606, original_job=159766662734,
    reviewed_release=review,
    original_partial_cache_sha256='91ac6cd1585e7ce701a3bc22dc0a4c3a7aeb90f1851b333e0bf23d465acf2b1b',
    original_partial_cache_blob='731edc7c90f833dcb0763334ad2cafbcf2c66f48',
    cohort_modules=3, cohort_endpoints=4, fresh_compiles=1,
    fresh_official_replays=1, unchanged_full_type_audits=1,
    original_target_objects_reused=2, old_dependency_native_processes=0,
    preparation='Root already completed the single data-only preparation: 86 original modules, 172 bindings, 858 snapshots, zero native processes. Do not repeat root preparation.',
    acceptance='No cohort acceptance until the fresh witness compile, same-object official replay, and unchanged complete four-endpoint audit pass. Original two modules remain expanded-audit pending.',
    active_workflow_path='.github/workflows/research-serotine8-nongrowth-overflow.yml',
    branch='research/serotine8-nongrowth-verify',
    activation='Read candidate exact critical files and parent/tree, current branch and candidate push runs. Nonforce expected-head update only; recreate same branch only if observed absent. Never mutate main.',
    cost_claim='The original timed-out declaration is unknown. The private structural-clock repair is a reviewed cost-risk repair, not a measured cause diagnosis.')
c['pending_even_parity_nonimage']['independent_review'] = dict(
    status='SOURCE_REVIEW_PASS_NATIVE_PENDING',
    file=pin((CP/'draft/Original1110EvenParityNonimage.invariant-review.json').read_bytes()))
c['pending_global_odd_count']['inactive_packet'] = dict(
    directory='standalone_oddcount_staging', control_sha256='12b99492824d7132d8e882a874176af0ad13d41da4ba7325603514573ae861b8',
    root_approved=False, preparation_executed=False, native_processes=0,
    status='Independent controller review in progress; 827 snapshots are a forecast only. Scope is separate from the active selective retry.')
c['pending_two_actual_edges'] = dict(status='SOURCE_UNDER_CONSTRUCTION_NATIVE_PENDING',
    coordination_event=5292,
    statement='Exclude prefix [18,1,1,1,1] in a second actual successor with both intermediate width and word computed from one admissible source; retain an actual one-edge witness 807301 -> 911009 with Original1110 clock and first palindrome at 4.',
    accepted_foundations='Use the accepted inverse predecessor API with singleton [9,0,10,10,0] and its empty actual predecessor set; no new automaton.',
    novelty='Existing Agent104Prefix620DataShortWords enumerates the two width6 words but supplies no inspected exact two-actual-edge exclusion. No 196 membership is claimed.')
c['checkpoint_publication_policy'] = 'Frozen reviewed retry candidate plus actual incomplete research. Candidate creation alone starts no job. Original failure and all original objects remain in ancestry. Activate only the same finite isolated branch after fresh source/ref/run readback. Main remains unchanged.'
(CP/'CONTINUATION_30.json').write_text(json.dumps(c, indent=2, sort_keys=True)+'\n')

payload = json.loads((STAGE/'inactive_publication_payload.json').read_text())
rows = {}
def add(path, target=None):
    raw = path.read_bytes()
    rel = target or path.relative_to(ROOT).as_posix()
    rows[rel] = dict(path=rel, mode='100644', type='blob', content=raw.decode(), **pin(raw))
for row in payload['text_rows']:
    add(ROOT/row['path'])
for row in payload['existing_blob_rows']:
    rows[row['path']] = dict(path=row['path'], mode='100644', type='blob', sha=row['sha'])
for name in ['approve_candidate.py','root_final_review.json',
             'partial_cache_and_controller.invariant-review.json',
             'preflight/evidence/preparation.json']:
    add(STAGE/name)
add(CP/'draft/Original1110EvenParityNonimage.invariant-review.json')
add(CP/'CONTINUATION_30.json')
add(Path(__file__))
add(STAGE/'workflow.yml', '.github/workflows/research-serotine8-nongrowth-overflow.yml')
out = CP/'checkpoint30_publication_payload.json'
out.write_text(json.dumps(list(rows.values()), ensure_ascii=False))
print(json.dumps(dict(rows=len(rows), payload=pin(out.read_bytes()),
    continuation=pin((CP/'CONTINUATION_30.json').read_bytes()),
    control=review['approved_control'], workflow=review['approved_workflow'])))
