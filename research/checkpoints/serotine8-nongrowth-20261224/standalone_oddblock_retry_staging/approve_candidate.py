#!/usr/bin/env python3
"""Apply reviewed root release metadata; no proof execution or network."""
import hashlib,json
from pathlib import Path
B=Path(__file__).resolve().parent
CP=B.parent
def pin(raw):
    return dict(bytes=len(raw),sha256=hashlib.sha256(raw).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest())
p=B/'packet/control.json';raw=p.read_bytes();c=json.loads(raw)
assert pin(raw)['sha256']=='23d7cd7e426ad0a6d5f80034af7e24d7debe3a3a5e0eb7eb7b7fd2533b408d1f'
assert c['root_review']['approved'] is False
assert (B/'pre_release/control.json').read_bytes()==raw
review_raw=(B/'partial_cache_and_controller.invariant-review.json').read_bytes();review=json.loads(review_raw)
assert pin(review_raw)['sha256']=='1793a6668b2313fabcb279052ef66f5fee2dbb3513ce0df7dfef1708d9ed561a'
assert review['status']=='SOURCE_AND_ORIGINAL_EVIDENCE_REVIEW_PASS_NO_CONCRETE_BLOCKING_DEFECT'
assert review['blocking_findings']==[]
prep_raw=(B/'preflight/evidence/preparation.json').read_bytes();prep=json.loads(prep_raw)
assert pin(prep_raw)['sha256']=='ee05d45894b981ea86f6d43b2704339d4150ed2c9416974d49e03fe1d63dc68f'
assert prep['native_processes']==0 and prep['snapshot_file_count']==858
assert prep['partial_reused_module_count']==2 and prep['planned_native_processes']==3
assert c['audit']['sha256']=='c6734f1d81ffa2802995f86e499be862b54f1396f0b64cc9e1ba21d29e904eba'
assert c['targets'][2]['sha256']=='8db807d39cbb3ad174b999842a275608896fe75a7a495cb5ffe049a8ee2afc4d'
source_review=CP/'standalone_oddblock_staging/performance_audit/Original1110OddBlockWitness_structural_clock_std.frontier-review.json'
assert pin(source_review.read_bytes())['sha256']=='b95a9dbd04e908654336416994510e92b4fd15f19f70cd072dac73fe4e23fb47'
c['root_review']={'approved':True,
 'status':'Root read the complete source delta, unchanged full4 audit, actual original partial receipts, full controller/publisher diff, inactive workflow, independent source/controller reviews, and successful one-time preparation. Exactly one fresh witness compile/replay plus unchanged full4 audit is approved; no mathematical acceptance is inferred.',
 'pre_release_control_sha256':pin(raw)['sha256'],
 'independent_controller_review_sha256':pin(review_raw)['sha256'],
 'witness_review_sha256':pin(source_review.read_bytes())['sha256'],
 'preparation_sha256':pin(prep_raw)['sha256'],'preparation_native_processes':0,
 'fresh_native_processes':3,'original_partial_modules_reused':2,'old_native_processes':0,
 'actual_failed_declaration':'UNKNOWN_EMPTY_ORIGINAL_LOG',
 'original_failure_carrier':'5269c31e0929274c237943d59f5572deca43859f'}
new=(json.dumps(c,sort_keys=True,indent=2)+'\n').encode()
wf=B/'workflow.yml';old_wf=wf.read_bytes()
assert old_wf==(B/'pre_release/workflow.yml').read_bytes()
assert old_wf.count(pin(raw)['sha256'].encode())==1
new_wf=old_wf.replace(pin(raw)['sha256'].encode(),pin(new)['sha256'].encode())
assert {k:v for k,v in json.loads(raw).items() if k!='root_review'}=={k:v for k,v in c.items() if k!='root_review'}
p.write_bytes(new);wf.write_bytes(new_wf)
result={'status':'ROOT_APPROVED_SELECTIVE_THREE_PROCESS_EXECUTION_NATIVE_PENDING',
 'pre_release_control':pin(raw),'approved_control':pin(new),
 'pre_release_workflow':pin(old_wf),'approved_workflow':pin(new_wf),
 'source_review':pin(source_review.read_bytes()),'controller_review':pin(review_raw),
 'actual_preparation':pin(prep_raw),
 'mutated_fields':['control.root_review','workflow.P196_EXPECTED_CONTROL'],
 'unchanged':['original86 dependency identities','original two source/object products and four PASS records','four complete imported endpoint types','fresh witness source7235','compiler/checker/runtime and resource bounds','controller and publisher code','nonforce isolated receipt publication'],
 'execution_plan':{'fresh_compiles':1,'fresh_official_replays':1,'full_four_type_audits':1,'reused_original_target_modules':2,'old_dependency_native':0},
 'current_mathematical_status':'Original two target modules have genuine strict compile/replay receipts but still await the unchanged full4 imported audit. Repaired witness and whole cohort are not accepted.',
 'root_native_processes':0,'ref_mutations':0}
(B/'root_final_review.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
print(json.dumps(result,indent=2))
