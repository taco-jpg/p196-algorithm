#!/usr/bin/env python3
"""Record root's completed source/controller review and bind the frozen job.

No native proof tool, network access, ref update or publication occurs here.
Run only after root has read the completed independent controller review.
"""
import hashlib,json
from pathlib import Path

HERE=Path(__file__).resolve().parent
CP=HERE.parent
PACKET=HERE/'packet'

def pin(raw):
    return {'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),
        'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}

review_raw=(HERE/'controller_review.json').read_bytes()
review=json.loads(review_raw)
assert 'PARTIAL' not in review['status'] and 'PASS' in review['status']
old_raw=(PACKET/'control.json').read_bytes()
old_hash=pin(old_raw)['sha256']
assert old_hash=='9dd3387de570bf51da302ec6beeaf97bb93b61f3177868dd52f4595e8b703bef'
assert (HERE/'pre_release/control.json').read_bytes()==old_raw
assert (HERE/'pre_release/workflow.yml').read_bytes()==(HERE/'workflow.yml').read_bytes()
c=json.loads(old_raw)
assert c['root_review']['approved'] is False
assert (c['new_module_count'],c['new_endpoint_count'],
        c['original_module_count'],c['planned_native_processes'])==(3,4,86,7)
assert c['required_source_ancestor']=='6d7a34dc97ec7081c01abb2371893c2331b66d21'
assert c['old_compilations_allowed'] is False and c['old_replays_allowed'] is False
assert c['publish_to_main'] is False
for name,expected in c['packet_files'].items():
    actual=pin((PACKET/name).read_bytes())
    assert all(actual[k]==expected[k] for k in actual),(name,actual,expected)
prep=json.loads((HERE/'preflight/evidence/preparation.json').read_text())
assert prep['status']=='PREPARED_ONLY_NO_NATIVE' and prep['native_processes']==0
assert prep['control_sha256']==old_hash and prep['snapshot_file_count']==827
c['root_review']={
    'approved':True,
    'status':'Root read all three exact sources, four complete intended types, independent source and controller reviews, original86 intake and the one successful preparation. Fixed3/4/7 hosted execution approved; native acceptance remains pending.',
    'independent_controller_review_sha256':pin(review_raw)['sha256'],
    'source_review_sha256':'e25a1af897551c0e7985641ef33bbb74a1e551590db16d6efef667933280c7b0',
    'witness_review_sha256':'2cb38ad0f2f3b089daf376fe0a7b5b83e8cc2933b350c39008b437fd98113a87',
    'pre_release_control_sha256':old_hash,
    'preparation_native_processes':0}
new_raw=(json.dumps(c,sort_keys=True,indent=2)+'\n').encode()
(PACKET/'control.json').write_bytes(new_raw)
new_hash=pin(new_raw)['sha256']
workflow=(HERE/'workflow.yml').read_text()
assert workflow.count(old_hash)==1
workflow=workflow.replace(old_hash,new_hash)
(HERE/'workflow.yml').write_text(workflow)
root_review={
    'status':'ROOT_REVIEWED_FIXED_THREE_SOURCE_FOUR_ENDPOINT_PACKET_NATIVE_PENDING',
    'source_ancestor':c['required_source_ancestor'],
    'control':pin(new_raw),'workflow':pin(workflow.encode()),
    'pre_release_control':pin(old_raw),'independent_controller_review':pin(review_raw),
    'gate':pin((PACKET/'gate.py').read_bytes()),
    'publisher':pin((PACKET/'publish_receipt.py').read_bytes()),
    'audit':c['audit'],'target_sources':c['targets'],
    'original_dependencies':86,'original_source_object_bindings':172,
    'preparation_snapshots':827,'preparation_native_processes':0,
    'planned_new_native_processes':7,'old_native_allowed':False,
    'mathematical_review':'The core retains computed reflected carries and a nonempty central odd/non9 interval. The actual196 consumer derives the same prior nongrowth at t-1 from exterior18. The literal witness contains no assumptions hiding nonemptiness and quantifies over every admissible predecessor width. No all-time P196 exclusion is asserted.',
    'approval_delta':'Only root_review and the workflow expected-control hash changed after preparation. Exact sources, audit, dependencies, helper/policy/runtime, limits and publisher remain unchanged.',
    'scope_exclusions':['No old native work','No main mutation','No alternate publisher or workflow','No high-odd/internal18918 controls in this cohort']}
(HERE/'root_final_review.json').write_text(json.dumps(root_review,sort_keys=True,indent=2)+'\n')
state=json.loads((CP/'CONTINUATION_26.json').read_text())
state.update(schema='serotine8-original196-continuation-v27',
    source_parent='6d7a34dc97ec7081c01abb2371893c2331b66d21',
    source_parent_tree='fea0d273294d6c039923d3cb839c8cebd4cea756')
pending=state['pending_oddblock']
pending['status']='ROOT_REVIEWED_FROZEN_THREE_SOURCE_FOUR_ENDPOINT_NATIVE_PENDING'
pending['frozen_next_cohort']['source_status']='All three sources and full four intended-type applications complete, independently reviewed; exact packet root-approved, actual native acceptance pending.'
pending['nonempty_exclusion_design']['source_status']='Complete hypothesis-free literal Lean witness and expanded audit reviewed; strict compilation/replay/axiom audit pending.'
pending['nonempty_exclusion_design']['source']=pin((CP/'draft/Original1110OddBlockWitness.lean.txt').read_bytes())
pending['nonempty_exclusion_design']['review']=pin((CP/'draft/Original1110OddBlockWitness.frontier-review.json').read_bytes())
pending['frozen_packet']={k:root_review[k] for k in ['control','workflow','gate','publisher','audit','independent_controller_review','preparation_snapshots','preparation_native_processes']}
pending['staging']='standalone_oddblock_staging'
pending['native_processes_observed']=0
(CP/'CONTINUATION_27.json').write_text(json.dumps(state,sort_keys=True,indent=2)+'\n')
print(json.dumps({'status':root_review['status'],'control':pin(new_raw),
    'workflow':pin(workflow.encode()),'root_review':pin((HERE/'root_final_review.json').read_bytes()),
    'continuation':pin((CP/'CONTINUATION_27.json').read_bytes())}))
